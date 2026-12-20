# export CUDA_VISIBLE_DEVICES=0,1,2,3,4,5,6,7 && bash run.sh patch.cuda.test
# export CUDA_VISIBLE_DEVICES=6,7,8,9 && bash run.sh patch.cuda.test
# nvidia-smi -i 0,1,2,3 -l 2
# ps -o user,cmd ww -p $pid
# pkill -9 python
# ps aux | grep run.py | grep -v grep | awk '{print $2}' | xargs -r kill
# nvidia-smi --query-compute-apps=pid --format=csv,noheader | xargs -r kill

import os, random, traceback

def test(count=200):
    import torch
    tensor = []
    if (CUDA_VISIBLE_DEVICES := os.environ.get('CUDA_VISIBLE_DEVICES')) and ',' in CUDA_VISIBLE_DEVICES:
        num_gpus = len(CUDA_VISIBLE_DEVICES.split(','))
    else:
        num_gpus = 1

    from multiprocessing import Process

    def worker(cuda):
        for i in range(count):
            print(f'iter: {i}, cuda:{cuda}')
            try:
                tensor.append(torch.LongTensor([0] * 10000000).to(cuda))
            except Exception as e:
                print(e)
                break
        print('sleep forever')
        import time
        time.sleep(2 ** 32)

    processes = []
    for cuda in range(num_gpus):
        p = Process(target=worker, args=(cuda,))
        processes.append(p)
        p.start()

    for p in processes:
        p.join()


def set_cuda_visible_devices():
    if (CUDA_VISIBLE_DEVICES := os.environ.get('CUDA_VISIBLE_DEVICES')) == '-1':
        device = 'cpu'
        rank = None
    else:
        device = 'cuda'
        rank = os.environ.get('RANK')
        if not CUDA_VISIBLE_DEVICES:
            # check if it is in a distributed environment:
            if rank or os.environ.get('MASTER_ADDR') or os.environ.get('WORLD_SIZE'):
                ...
            else:
                try:
                    if CUDA_VISIBLE_DEVICES := availableGPU():
                        os.environ["CUDA_VISIBLE_DEVICES"] = CUDA_VISIBLE_DEVICES
                except Exception as e:
                    print(e)
                    traceback.print_exc()
        if rank:
            rank = int(rank)
    if not rank:
        print(f'use {device} device')


def selcect_single_free_device(ids):
    for i in range(len(ids)):
        try:
            file = f"cuda:{ids[i]}.lock"
            if os.path.exists(file):
                continue

            with open(file, 'w+') as _:
                return i
        except Exception as e:
            print(e)
            traceback.print_exc()
    print('failed to select a device id, returning -1')
    return -1


def availableGPU():
# pip dependency:
# pip install nvidia-ml-py3
    try:
        import pynvml  # @UnresolvedImport
        pynvml.nvmlInit()
    except Exception as e:
        print(e, 'failed to import pynvml')
        return
# shutil.copy('C:/Windows/System32/nvml.dll', 'C:/Program Files/NVIDIA Corporation/NVSMI/nvml.dll')
# fix: copy C:\Windows\System32\nvml.dll and paste to C:\Program Files\NVIDIA Corporation\NVSMI\nvml.dll

    maxFreeMemory = 0
    maxFreeMemoryID = 0
    for i in range(pynvml.nvmlDeviceGetCount()):
        print('the %dth GPU info:' % i)
        handle = pynvml.nvmlDeviceGetHandleByIndex(i)
        meminfo = pynvml.nvmlDeviceGetMemoryInfo(handle)
        print('used memory = ', meminfo.used / (1 << 20))
        print('free memory = ', meminfo.free / (1 << 20))
        print('total memory = ', meminfo.total / (1 << 20))
        if meminfo.free > maxFreeMemory:
            maxFreeMemoryID = i
            maxFreeMemory = meminfo.free

    print('GPU with the maximum Free Memory is %d, with Free Memory of %f MiB' % (maxFreeMemoryID, maxFreeMemory / (1 << 20)))

    ids = {maxFreeMemoryID}
    for i in range(pynvml.nvmlDeviceGetCount()):
        if i == maxFreeMemoryID:
            continue
        handle = pynvml.nvmlDeviceGetHandleByIndex(i)
        meminfo = pynvml.nvmlDeviceGetMemoryInfo(handle)
        print('meminfo.free =', meminfo.free)
        print('maxFreeMemory * 0.9 =', maxFreeMemory * 0.9)
        if meminfo.free > maxFreeMemory * 0.99:
            ids.add(i)

    print('ids =', ids)

    if num_gpus := os.environ.get('num_gpus'):
        num_gpus = int(num_gpus)
        print('num_gpus =', num_gpus)
        ids = [id for id in ids if not os.path.exists(f'cuda:{id}.lock')]

        device_id = []
        for _ in range(num_gpus):
            index = selcect_single_free_device(ids)
            if index >= 0:
                device_id.append(ids.pop(index))

        device_id = ','.join([str(j) for j in device_id])
    else:
        device_id = [*ids][random.randrange(0, len(ids))]
        device_id = str(device_id)
    print('selected device_id =', device_id)

    return device_id


def to_device(args, device):
    match args:
        case list() | tuple():
            return type(args)(arg.to(device) for arg in args)
        case dict():
            return {key: value.to(device) for key, value in args.items() if value is not None}
        case _:
            return args.to(device)
