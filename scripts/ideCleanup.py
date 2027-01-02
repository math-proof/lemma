"""Private Linux process checks for ideInfo.js. Only signal a pinned server PID."""
import json
import os
from pathlib import Path
import signal
import sys

PROC = Path('/proc')
ROOTS = {
    'Trae': ('.trae-cn-server', '.trae-server'),
    'CodeBuddy': ('.codebuddy-server-cn', '.codebuddy-server'),
    'Cursor': ('.cursor-server',),
    'Qoder': ('.qoder-cn', '.qoder'),
}


def matches(proc, label):
    if proc.stat().st_uid != os.getuid():
        return False
    exe = (proc / 'exe').readlink()
    if label == 'Codex':
        # The desktop launches arbitrary WSL commands. Only native Codex
        # stdio servers have an unambiguous disposable helper role.
        args = (proc / 'cmdline').read_bytes().rstrip(b'\0').split(b'\0')
        return (exe.name == 'codex' and os.path.basename(args[0]) == b'codex'
                and args[1:] in ([b'mcp-server'], [b'app-server'],
                                 [b'app-server', b'--listen', b'stdio://'],
                                 [b'app-server', b'--listen=stdio://']))
    for folder in ROOTS[label]:
        base = Path.home() / folder
        if not exe.is_relative_to(base):
            continue
        rel = exe.relative_to(base)
        if label == 'Qoder':
            return (exe.name in ('qoder-worker-runtime', 'qoder-runtime-host')
                    and rel.match('remote/protocol-*/installs/*/*/bin/' + exe.name))
        if exe.name != 'node':
            return False
        args = (proc / 'cmdline').read_bytes().split(b'\0')
        return os.fsencode(exe.parent / 'out/server-main.js') in args[1:2]
    return False


def children(proc):
    tasks = list((proc / 'task').iterdir())
    if not tasks:
        raise ProcessLookupError()
    return {PROC / pid for task in tasks for pid in (task / 'children').read_text().split()}


def idle_listener(proc, descriptors, workers):
    # Match the server's own listening socket in this network namespace.
    if (proc / 'ns/net').readlink() != (PROC / 'self/ns/net').readlink():
        return False
    sockets = {fd[8:-1] for fd in descriptors if fd.startswith('socket:[')}
    worker_sockets = set()
    for child in workers:
        for fd in (child / 'fd').iterdir():
            target = os.readlink(fd)
            if target.startswith('socket:['):
                worker_sockets.add(target[8:-1])
    rows = []
    for name in ('tcp', 'tcp6'):
        for line in (proc / 'net' / name).read_text().splitlines()[1:]:
            fields = line.split()
            rows.append((fields[1].split(':')[-1], fields[3], fields[9]))
    ports = {port for port, state, inode in rows if state == '0A' and inode in sockets}
    return bool(ports) and not any(state != '0A' and (port in ports or inode in sockets or inode in worker_sockets)
                                   for port, state, inode in rows)


def bundled_worker(child, exe, label):
    binary = (child / 'exe').readlink()
    if label == 'Trae' and binary in {
        exe.parent / 'trae-helper', exe.parent / 'modules/ai-agent/bin/agent-tool-host',
        exe.parent / 'modules/ai-agent/harness-server',
    }:
        return True
    if binary != exe:
        return False
    scripts = {'bootstrap-fork.js', 'remoteProcessMonitorWorker.js', 'tsserver.js', 'typingsInstaller.js'}
    if label == 'Trae':
        scripts.add('cue.js')
    for arg in (child / 'cmdline').read_bytes().split(b'\0')[1:]:
        if arg.startswith(b'-'):
            continue
        script = Path(os.fsdecode(arg))
        return script.name in scripts and script.resolve().is_relative_to(exe.parent)
    return False


def check(proc, label, start):
    stat = (proc / 'stat').read_text().rsplit(')', 1)[1].split()
    if stat[19] != start or not matches(proc, label):
        return 'identity changed'
    # Trae's WSL launcher supplies a pseudo-terminal even to background servers.
    if stat[4] != '0' and (label in ('Qoder', 'Codex') or b'--start-server' not in
                           (proc / 'cmdline').read_bytes().split(b'\0')):
        return 'controlling terminal'
    age = float((PROC / 'uptime').read_text().split()[0]) - int(start) / os.sysconf('SC_CLK_TCK')
    if age < 300:
        return 'too new'
    descriptors = [os.readlink(fd) for fd in (proc / 'fd').iterdir()]
    if label in ('Qoder', 'Codex'):
        if stat[1] != '1' or children(proc):
            return 'attached or has children'
        if any(fd.startswith(('socket:', 'pipe:', '/dev/pts/', '/dev/tty', '/dev/vsock'))
               for fd in descriptors):
            return 'open communication channel'
        if label == 'Codex':
            tasks = list((proc / 'task').iterdir())
            if not tasks or stat[0] != 'S' or any(
                    (task / 'stat').read_text().rsplit(')', 1)[1].split()[0] != 'S'
                    for task in tasks):
                return 'active thread'
            if any(fd.name in ('0', '1') and os.readlink(fd) != '/dev/null'
                   for fd in (proc / 'fd').iterdir()):
                return 'stdio still attached'
        return None
    # Preserve terminals, builds, agents and any unrecognized descendant.
    exe = (proc / 'exe').readlink()
    pending = list(children(proc))
    seen = set()
    while pending:
        child = pending.pop()
        if child in seen or child.stat().st_uid != os.getuid() or not bundled_worker(child, exe, label):
            return 'other work in server tree'
        seen.add(child)
        pending.extend(children(child))
    if not idle_listener(proc, descriptors, seen):
        return 'connected or no verified idle TCP listener'
    return None


def inspect(label, candidates):
    if candidates is None:
        candidates = []
        for proc in PROC.glob('[0-9]*'):
            try:
                if matches(proc, label):
                    start = (proc / 'stat').read_text().rsplit(')', 1)[1].split()[19]
                    candidates.append(dict(pid=int(proc.name), start=start))
            except OSError:
                continue
        apply = False
    else:
        apply = True
    for item in candidates:
        pid = item['pid']
        proc = PROC / str(pid)
        try:
            handle = os.pidfd_open(pid)
            try:
                item['reason'] = check(proc, label, item['start'])
                if apply and not item['reason']:
                    signal.pidfd_send_signal(handle, signal.SIGTERM)
            finally:
                os.close(handle)
        except (OSError, IndexError, ValueError) as error:
            item['reason'] = 'cannot verify or signal process: ' + str(error)
    return candidates


if __name__ == '__main__':
    if os.geteuid() == 0:
        sys.exit('run as your WSL user without sudo')
    print(json.dumps(inspect(sys.argv[1], json.load(sys.stdin))))
