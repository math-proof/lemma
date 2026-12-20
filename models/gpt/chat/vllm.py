import json, sys, time, warnings, psutil, subprocess, socket, errno

from patch.pipelines import rollout_main


# RolloutArguments-accepted keys (from DeployArguments, VllmArguments, etc.); others are training-only.
_ROLLOUT_KEYS = frozenset({
    'host', 'port', 'vllm_server', 'gpu_memory_utilization', 'vllm_gpu_memory_utilization',
    'model_max_length', 'vllm_max_model_len', 'max_model_len', 'torch_dtype',
    'vllm_data_parallel_size', 'data_parallel_size', 'vllm_tensor_parallel_size', 'vllm_pipeline_parallel_size',
    'vllm_enforce_eager', 'enforce_eager', 'vllm_use_async_engine', 'tp', 'pp',
    'vllm_enable_lora', 'vllm_max_lora_rank', 'lora_rank'
})

# Map rlhf kwargs to RolloutArguments field names
_KWARG_TO_ARG = {
    'model_max_length': 'max_model_len',
    'gpu_memory_utilization': 'vllm_gpu_memory_utilization',
    'tp': 'vllm_tensor_parallel_size',
    'pp': 'vllm_pipeline_parallel_size'
}

DEFAULT_VLLM_PORT = 8000


def _get_procs_on_port(port: int):
    procs = set()
    for proc in psutil.process_iter(['pid', 'name']):
        try:
            for conn in proc.net_connections(kind='inet'):
                if conn.laddr.port == port:
                    procs.add(proc)
                    for child in proc.children(recursive=True):
                        procs.add(child)
        except (psutil.AccessDenied, psutil.NoSuchProcess):
            pass
    return procs


def _parse_enginecore_csv(stdout: str) -> list[int]:
    pids: list[int] = []
    for line in stdout.strip().splitlines():
        line = line.strip()
        if not line or ',' not in line:
            continue
        pid_part, _, name_part = line.partition(',')
        try:
            pid = int(pid_part.strip())
        except ValueError:
            continue
        if name_part.strip() == 'VLLM::EngineCore':
            pids.append(pid)
    return list(dict.fromkeys(pids))


def _vllm_enginecore_pids_from_nvidia_smi() -> list[int]:
    try:
        proc = subprocess.run(
            [
                'nvidia-smi',
                '--query-compute-apps=pid,process_name',
                '--format=csv,noheader',
            ],
            capture_output=True,
            text=True,
            timeout=30,
        )
    except (FileNotFoundError, subprocess.TimeoutExpired, OSError):
        return []
    if proc.returncode != 0 or not (proc.stdout or '').strip():
        return []
    return _parse_enginecore_csv(proc.stdout)


def _kill_port(port: int):
    procs_to_kill = _get_procs_on_port(port)

    for proc in procs_to_kill:
        try:
            proc.terminate()
        except psutil.NoSuchProcess:
            pass

    if procs_to_kill:
        time.sleep(2)

    for proc in procs_to_kill:
        try:
            if proc.is_running():
                proc.kill()
        except psutil.NoSuchProcess:
            pass

    if _get_procs_on_port(port):
        print(f"Error: port {port} is occupied and difficult to kill.", file=sys.stderr)
        sys.exit(1)


def _terminate_procs_on_port_soft(port: int) -> None:
    """SIGTERM/SIGKILL processes psutil ties to ``port`` (no ``sys.exit`` if some remain)."""
    procs = _get_procs_on_port(port)
    for proc in procs:
        try:
            proc.terminate()
        except psutil.NoSuchProcess:
            pass
    if procs:
        time.sleep(1)
    for proc in procs:
        try:
            if proc.is_running():
                proc.kill()
        except psutil.NoSuchProcess:
            pass


def _format_psutil_port_users(port: int) -> str:
    lines = []
    for proc in _get_procs_on_port(port):
        try:
            lines.append(f'  pid={proc.pid} name={proc.name()!r}')
        except psutil.NoSuchProcess:
            pass
    if not lines:
        return '  (psutil: no processes with IPv4 laddr on this port — bind may still fail e.g. IPv6-only listener)'
    return '\n'.join(lines)


def _wait_tcp_port_bindable_like_find_free_port(
    port: int,
    *,
    initial_sleep_sec: float = 1.0,
    attempts: int = 32,
    interval_sec: float = 2.0,
) -> None:
    """Block until ``bind(('', port))`` succeeds — same probe as inside ``find_free_port``.

    After ``_kill_port``, the kernel may need time (``TIME_WAIT``, socket teardown). We sleep
    ``initial_sleep_sec`` once, then retry the bind every ``interval_sec`` up to ``attempts`` times.
    With defaults, there are up to ``attempts - 1`` sleeps (``32 - 1`` × ``2`` s ≈ **62 s** of waits
    between bind attempts, plus ``initial_sleep_sec``).

    Only ``EADDRINUSE`` is retried; other errors exit immediately. Every few failures we run a
    soft kill again in case new listeners appeared. This is **not** an infinite loop: at most
    ``attempts`` bind tries, then ``sys.exit(1)``.
    """
    if port < 0 or port > 65535:
        print(f'Error: invalid TCP port: {port}', file=sys.stderr)
        sys.exit(1)
    time.sleep(initial_sleep_sec)
    last_exc: OSError | None = None
    for attempt in range(1, attempts + 1):
        try:
            with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as sock:
                sock.bind(('', port))
            return
        except OSError as exc:
            last_exc = exc
            if exc.errno != errno.EADDRINUSE:
                print(
                    f'Error: port {port} bind failed with non-retryable errno {exc.errno}: {exc!r}',
                    file=sys.stderr,
                )
                sys.exit(1)
            if attempt % 4 == 0:
                _terminate_procs_on_port_soft(port)
            if attempt < attempts:
                msg = (
                    f'Port {port} not bindable yet ({exc!r}); sleeping {interval_sec}s '
                    f'(retry {attempt}/{attempts}).'
                )
                if attempt == 1:
                    warnings.warn(msg, UserWarning, stacklevel=2)
                elif attempt % 6 == 0:
                    print(f'WARNING: {msg}', file=sys.stderr)
                time.sleep(interval_sec)
    else:
        print(
            f'Error: port {port} still EADDRINUSE after {initial_sleep_sec}s grace + '
            f'{attempts} bind attempts ({interval_sec}s apart). Not an infinite loop — giving up.\n'
            f'Processes psutil associates with this port:\n{_format_psutil_port_users(port)}\n'
            'Hint: on Linux run as root: ss -ltnp "sport = :%d"  or  lsof -iTCP:%d -sTCP:LISTEN'
            % (port, port),
            file=sys.stderr,
        )
        sys.exit(1)


def _kill_vllm_enginecore_processes():
    """Kill every compute PID named ``VLLM::EngineCore`` from ``nvidia-smi`` on this host."""
    pids = _vllm_enginecore_pids_from_nvidia_smi()
    for pid in pids:
        try:
            psutil.Process(pid).terminate()
        except psutil.NoSuchProcess:
            pass
    if pids:
        time.sleep(2)
    for pid in pids:
        try:
            p = psutil.Process(pid)
            if p.is_running():
                p.kill()
        except psutil.NoSuchProcess:
            pass


def _kwargs_to_argv(model_path, **kwargs):
    kwargs = {k: v for k, v in kwargs.items() if k in _ROLLOUT_KEYS and v is not None and v != 'null'}
    if lora_rank := int(kwargs.pop('lora_rank', 0)):
        kwargs['vllm_enable_lora'] = True
        kwargs['vllm_max_lora_rank'] = lora_rank
    
    argv = ['--model', str(model_path)]
    if vllm_server := kwargs.pop('vllm_server', None):
        s = str(vllm_server).strip()
        if ':' in s:
            host, _, port = s.rpartition(':')
        else:
            host, port = s, str(DEFAULT_VLLM_PORT)
        if host:
            argv.extend(['--host', host])
        port = (port or str(DEFAULT_VLLM_PORT)).strip() or str(DEFAULT_VLLM_PORT)
        try:
            port_i = int(port)
        except ValueError:
            port_i = DEFAULT_VLLM_PORT
            port = str(port_i)
        _kill_vllm_enginecore_processes()
        _kill_port(port_i)
        _wait_tcp_port_bindable_like_find_free_port(port_i)
        argv.extend(['--port', port])
    for k, v in kwargs.items():
        if v is None or v == 'null':
            continue
        arg_key = _KWARG_TO_ARG.get(k, k)
        key = arg_key.replace('_', '-')
        if isinstance(v, bool):
            if v:
                argv.append(f'--{key}')
        else:
            argv.extend([f'--{key}', str(v)])
    argv.extend(['--vllm_engine_kwargs', json.dumps({'load_format': 'auto'})])
    return argv


class _VLLMInstance:
    @staticmethod
    def rollout(model_path, **kwargs):
        return rollout_main(_kwargs_to_argv(model_path, **kwargs))


instance = _VLLMInstance()
