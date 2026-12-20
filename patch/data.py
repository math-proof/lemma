import numpy, random, torch, std, os, math, json, traceback, warnings, types, regex as re
from functools import reduce
from inspect import isgenerator
from math import sqrt
from tqdm import tqdm
from std import computed, Object, prod
from std.data import create_memmap
from std.file import mkdir
from . import DistributedModule


# equivalent to torch.utils.data.Dataset
class DataSet(DistributedModule):

    def __init__(self, padding, batch_size=None, **kwargs):
        self.padding = padding
        self.batch_size = batch_size
        if data_parallel_size := kwargs.get('data_parallel_size', 0):
            self.__dict__['world_size'] = data_parallel_size
        self.data_parallel_group = kwargs.get('data_parallel_group', None)
        self.data_parallel_rank = kwargs.get('data_parallel_rank', 0)
        self.model_max_length = kwargs.get('model_max_length', 0)

    @computed
    def metadata(self):
        return {
            'batch_size': self.batch_size,
            'model_max_length': self.model_max_length,
        }

    def to_numpy(self, batch):
        return tuple(
            (
                tuple(
                    padding(batch)
                    for [*batch], padding in zip(zip(*batch), padding)
                ) if isinstance(padding, tuple) else tuple(
                    padding(batch)
                    for [*batch] in zip(*batch)
                )
            ) if isinstance(batch[0], tuple) else \
                padding(batch)
            for [*batch], padding in zip(zip(*batch), self.padding)
        )

    # https://pytorch.org/docs/stable/data.html#working-with-collate-fn
    def collate_fn(self, batch):
        return tuple(
            tuple(
                torch.from_numpy(input)
                for input in input
            ) if isinstance(input, tuple) else \
                torch.from_numpy(input)
            for input in self.to_numpy(batch)
        )

    expert_model_parallel_size = 0
    def batches(self, data, batch_size):
        expert_model_parallel_size = self.expert_model_parallel_size
        if isinstance(batch_size, int):
            if expert_model_parallel_size:
                size = len(data)
                if rem := size % expert_model_parallel_size:
                    del data[-rem:]
                [*data] = std.batches(data, expert_model_parallel_size)
                for batches in std.batches(data, batch_size):
                    seq_length = DataInstance.max_seq_length(batches)
                    for batch in zip(*batches):
                        batch[-1].set_seq_length(seq_length, self.padding)
                        yield batch
            else:
                yield from std.batches(data, batch_size)
        else:
            # precondition: seq_length of each data instance has been sorted ascendingly
            if expert_model_parallel_size:
                batch_size *= expert_model_parallel_size
            max_batch_memory = data[-1].max_memory_allocated(self.model_max_length, batch_size) # the maximum memory size of a batch
            batch_size = int(batch_size) or 1

            def key(i):
                def key(batch_size):
                    if isinstance(batch_size, int):
                        return data[i + batch_size - 1].memory_size(batch_size)
                    return batch_size
                return key

            def binary_search(i, batch_size, _batch_size):
                # precondition:
                assert batch_size < _batch_size
                assert data[i + batch_size - 1].memory_size(batch_size) <= max_batch_memory
                assert data[i + _batch_size - 1].memory_size(_batch_size) > max_batch_memory

                indices = tuple(range(batch_size, _batch_size))
                index = std.binary_search(indices, max_batch_memory, key=key(i))
                if index < len(indices):
                    batch_size = indices[index]
                    exceed = data[i + batch_size - 1].memory_size(batch_size) > max_batch_memory
                else:
                    assert index == len(indices)
                    exceed = True

                if exceed:
                    assert index
                    batch_size = indices[index - 1]
                    assert data[i + batch_size - 1].memory_size(batch_size) <= max_batch_memory
                return batch_size

            i = 0
            # the seq_length of data is sorted ascendingly, batch_size will be decreasing
            if data[batch_size - 1].memory_size(batch_size) < max_batch_memory:
                # try to estimate the initial batch_size
                _batch_size = max(1, int(data[batch_size - 1].estimate_batch_size(max_batch_memory)))
                _batch_size = min(_batch_size, len(data))
                if _batch_size > batch_size:
                    if data[_batch_size - 1].memory_size(_batch_size) > max_batch_memory:
                        # _batch_size has been over-estimated! using binary_search to locate a more proper estimate
                        batch_size = binary_search(i, batch_size, _batch_size)
                    else:
                        # the current estimate of _batch_size is within the range of max_batch_memory
                        batch_size = _batch_size

            while i < len(data):
                if batch_size > 1:
                    if i + batch_size - 1 >= len(data):
                        batch_size = len(data) - i
                    if data[i + batch_size - 1].memory_size(batch_size) > max_batch_memory:
                        _batch_size = max(1, int(data[i + batch_size - 1].estimate_batch_size(max_batch_memory)))
                        # use binary_search to find a lower yet better estimate:
                        batch_size = binary_search(i, _batch_size, batch_size)

                if expert_model_parallel_size:
                    mini_batch_size, rem = divmod(batch_size, expert_model_parallel_size)
                    if rem:
                        batch_size -= rem
                        if not batch_size:
                            break
                    seq_length = data[i + batch_size - 1].seq_length
                    for batch in std.batches(data[i:i + batch_size], mini_batch_size):
                        batch[-1].set_seq_length(seq_length, self.padding)
                        yield batch
                else:
                    yield data[i:i + batch_size]
                i += batch_size

    def yield_from_batches(self, generator, batch_size, chunk_size, **kwargs):
        sort = kwargs.pop('sort', self.world_size * batch_size > 1) if isinstance(batch_size, int) else True
        reverse = False
        chunks = 0
        for chunk in std.batches(generator, chunk_size):
            if sort:
                chunk = counting_sort(chunk)
                if reverse:
                    [*chunk] = self.batches(chunk, batch_size)
                    chunk = reversed(chunk)
                else:
                    chunk = self.batches(chunk, batch_size)
                reverse = not reverse
            else:
                chunk = self.batches(chunk, batch_size)
            yield from chunk
            chunks += 1
        self.chunks = chunks


class DataLoader(DataSet):

    def __init__(self,generator, padding=None, **kwargs):
        DataSet.__init__(self, padding, **kwargs)
        if isgenerator(generator):
            if kwargs.get('cache_path', None):
                with self.barrier:
                    dataset = MemoryMapDataset(padding, generator=tqdm(generator, desc="load data"), **kwargs)
                    reload = kwargs.pop('reload', None) or dataset.need_reload(self.data_parallel_group)
                    if not kwargs['local_rank'] and reload:
                        dataset.process(**kwargs)

                dataset.create_memmap()
                self.dataset = dataset
                self.distribute(**kwargs)
                return

            generator = [*generator]

        elif isinstance(generator, types.FunctionType):
            if generator.__code__.co_argcount == 1 and kwargs.get('cache_path', None):
                assert hasattr(generator, 'dataset')
                dataset = MemoryMapDataset(padding, **kwargs)
                if kwargs.pop('reload', None) or dataset.need_reload():
                    multi_dataset = MultiProcessorDataset(padding, generator=generator, **kwargs)
                    if self.is_distributed and torch.distributed.get_world_size() > 1:
                        with self.barrier:
                            multi_dataset.process(**kwargs)

                        with self.barrier:
                            rank = torch.distributed.get_rank()
                            gather_list = None if rank else [torch.tensor(0, dtype=torch.int, device='cuda') for _ in range(torch.distributed.get_world_size())]
                            # https://pytorch.org/docs/stable/distributed.html#torch.distributed.gather
                            torch.distributed.gather(
                                torch.tensor(multi_dataset.chunks, dtype=torch.int, device='cuda'),
                                gather_list
                            )

                            if not rank:
                                multi_dataset.merge_memmap(gather_list)
                    else:
                        multi_dataset.process(**kwargs)

                dataset.create_memmap()
                self.dataset = dataset
                self.distribute(**kwargs)
            else:
                self.dataset = GeneratorDataset(generator, padding, **kwargs)
                # a dataset of generator is always assumed to be shuffled
                self.is_shuffled = not self.dataset.dataset  # this value will be inverted at the beginning of fit-generator
            return

        if kwargs.get('sort', True) and self.batch_size > 1:
            self.original_list = generator
            self.training_list = counting_sort(generator)
        else:
            self.training_list = generator

        self.dataset = [self.collate_fn(batch) for batch in self.batches(self.training_list, self.batch_size)]

        self.distribute(**kwargs)

    def distribute(self, shuffle=None, data_parallel_rank=0, **kwargs):
        world_size = self.world_size
        if world_size > 1:
            total_size = len(self.dataset)
            # if zero_stage > 0, drop last remainder of the dataset!
            total_size -= total_size % world_size
            self.dataset = self.dataset[data_parallel_rank:total_size:world_size]

        if kwargs.get('sort', True):
            if shuffle:
                self.shuffle()
        else:
            shuffle = True
        self.is_shuffled = shuffle
        if not kwargs.get('local_rank', 0) and (cache_path := kwargs.get('cache_path', None)):
            with open(cache_path + 'metadata.json', 'w') as file:
                json.dump(self.metadata, file)

    def predict(self, model, numpy=True):
        return self.reorder(model.predict_generator(self), numpy=numpy)

    def reorder(self, y_pred, **kwargs):
        if not hasattr(self, 'original_list'):
            return y_pred

        for inst, result in zip(self.training_list, y_pred):
            inst.result = result
        y_pred = [inst.result for inst in self.original_list]

        if kwargs.get('numpy'):
            y_pred = numpy.array(y_pred)
        return y_pred

    def __getitem__(self, index):
        return self.dataset[index]

    def shuffle(self):
        if isinstance(self.dataset, list):
            random.shuffle(self.dataset)
        else:
            self.dataset.shuffle()

    def __len__(self):
        return len(self.dataset)

    def on_epoch_end(self):
        print('\none epoch has ended!')


def counting_sort(data, *indices, axis=0):
    if indices:
        buckets = []
        attr, *indices = indices
        for inst in data:
            tensor = std.getitem(inst, *attr)

            seq_length = get_tensor_shape(tensor, axis)
            assert seq_length > 0

            if len(buckets) < seq_length:
                buckets += [None] * (seq_length - len(buckets))

            index = seq_length - 1

            if buckets[index] is None:
                buckets[index] = []

            buckets[index].append(inst)

        instances = []
        # concatenate all the instances order by seq_length
        for batches in buckets:
            if batches:
                if axis + 1 < len(get_tensor_shape(std.getitem(batches[0], *attr))):
                    batches = counting_sort(batches, attr, *indices, axis=axis + 1)
                elif indices:
                    batches = counting_sort(batches, *indices)
                instances += batches
        return instances
    else:
        indices = []
        for i, args in enumerate(data[0].args):
            if isinstance(args, tuple):
                for j, args in enumerate(args):
                    if isinstance(args, list):
                        indices.append((i, j))
            elif isinstance(args, list):
                indices.append((i,))

        return counting_sort(data, *indices, axis=0)


def get_tensor_shape(tensor, axis=None):
    if axis is None:
        shape = []
        axis = 0
        first = tensor
        while isinstance(first, (list, tuple)):
            shape.append(get_tensor_shape(tensor, axis))
            first = first[0]
            axis += 1

        return shape

    else:
        if axis:
            return max(get_tensor_shape(tensor[i], axis - 1) for i in range(len(tensor)))
        return len(tensor)


class SlicedOrder:

    def __init__(self, order, world_size, rank):
        self.rank = rank
        self.order = order
        self.world_size = world_size

    def __getitem__(self, index):
        index = self.order[index]
        return index * self.world_size + self.rank

    def __len__(self):
        return len(self.order)


class MemoryMapDataset(DataSet):

    def __init__(self, padding, cache_path=None, generator=None, **kwargs):
        DataSet.__init__(self, padding, **kwargs)
        self.cache_path = cache_path
        mkdir(cache_path)

        # _file_input stores the actual numpy data
        self._file_input = []
        # _file_shape stores the shape of numpy data
        self._file_shape = []
        # _file_index stores the accumulative indices of numpy data for indexing purposes
        self._file_index = []

        # _inputs_size stores the cumulative offset of numpy data for indexing purposes
        self._inputs_size = []
        self.generator = generator

        self.local_rank = kwargs.get('local_rank')

    def create_memmap(self):
        if not self._file_index:
            self.cache_initial()

        def cache_memmap(files):
            for i, file in enumerate(files):
                if isinstance(file, list):
                    for j, file in enumerate(file):
                        files[i][j] = create_memmap(file.name)
                else:
                    files[i] = create_memmap(file.name)

        cache_memmap(self._file_index)
        cache_memmap(self._file_input)
        cache_memmap(self._file_shape)
        if self.local_rank is None:
            self.order = range(self.total_length)
        else:
            self.create_order_file()

    @property
    def _file_order(self):
        return self.cache_path + 'order.uint64'

    def create_order_file(self, shuffle=False):
        _file_order = self._file_order
        with self.barrier:
            if not self.local_rank:
                order = [*range(self.total_length // self.world_size)]
                if shuffle:
                    random.shuffle(order)
                with open(_file_order, mode='wb') as file:
                    file.write(numpy.array(order, dtype=numpy.uint64).tobytes())
                    file.flush()
                    os.fsync(file.fileno())  # force durability

        self.order = create_memmap(_file_order, mode='r+')

    def create_sliced_order(self):
        if self.world_size > 1:
            self.order = SlicedOrder(self.order, self.world_size, self.data_parallel_rank)

    def __getitem__(self, index):
        if isinstance(index, int):
            index = int(self.order[index])
            return tuple(
                tuple(
                    self.from_numpy(index, i, j)
                    for j in range(len(file))
                ) if isinstance(file, list) else \
                    self.from_numpy(index, i)
                for i, file in enumerate(self._file_index)
            )
        else:
            assert isinstance(index, slice)
            assert index.step == self.world_size
            assert index.start == self.data_parallel_rank
            self.create_sliced_order()
            return self

    def __len__(self):
        return len(self.order)

    def shuffle(self):
        if self.is_distributed and torch.distributed.get_world_size() > 1:
            self.create_order_file(True)
            self.create_sliced_order()
        else:
            if isinstance(self.order, range):
                self.order = [*self.order]
            random.shuffle(self.order)

    @property
    def total_length(self):
        assert self._file_index, "possible causes: empty dataset!"
        file = self._file_index[-1]
        if isinstance(file, list):
            file = file[0]
        return file.shape[0]

    def from_numpy(self, *args):
        return torch.from_numpy(self.get_numpy(*args))

    def get_numpy(self, index, *indices):
        file_index = std.getitem(self._file_index, *indices)
        file_shape = std.getitem(self._file_shape, *indices)

        step = file_shape.shape[0] // file_index.shape[0]
        start = step * index
        shape = file_shape[start:start + step]

        start = int(file_index[index])
        # here s.dtype = uint16, but multiplication can result in uint32/uint64
        size = prod(int(s) for s in shape)
        return std.getitem(self._file_input, *indices)[start:start + size].reshape(shape)

    def cache_exists(self):
        return any(re.match(r'input\[', filename) for filename in os.listdir(self.cache_path))

    def need_reload(self, group=None):
        reload = True
        if self.cache_exists() and os.path.isfile(meta_file := self.cache_path + 'metadata.json'):
            with open(meta_file, 'r') as file:
                reload = self.metadata != json.load(file)
        if torch.cuda.is_available():
            reload = torch.tensor(reload, dtype=torch.uint8, device='cuda')
            if self.is_distributed:
                reload = self.all_reduce(reload, group=group)
            reload = reload.item()
        return reload

    def __enter__(self):
        self.cache_clear()
        return self

    def __exit__(self, *args):
        self.cache_close()

    @classmethod
    def release(cls, mm):
        mm._mmap.close()
        if os.path.isfile(mm.filename):
            os.remove(mm.filename)

    def cache_clear(self):
        # remove the file handles to prevent the creation of .nfs* files; but in SSD, it isn't mandatory
        for files in (self._file_input, self._file_shape, self._file_index):
            for file in files:
                if isinstance(file, list):
                    for file in file:
                        self.release(file)
                else:
                    self.release(file)
        # todo: _file_order need also be deleted?
        # remove superfluous files which might hinder the data flow, hint: os.listdir might not be reliable in NFS system!
        for filename in os.listdir(self.cache_path):
            filename = self.cache_path + filename
            if os.path.isfile(filename):
                os.remove(filename)

    def cache_initial(self):
        # os.listdir is not reliable on nfs system since file does exist but is invisible on nfs!
        for filename in os.listdir(self.cache_path):
            if m:= re.match(r'(\w+)\[(\S+)\]\.\w+', filename):
                std.setitem(getattr(self, '_file_' + m[1]), *(int(i) for i in m[2].split(',')), Object(name=self.cache_path + filename))

    def get_file(self, *indices, name='', ext=''):
        file = getattr(self, '_file_' + name)
        if value := std.getitem(file, *indices):
            return value

        filename = self.cache_path + f'{name}[%s].{ext}'
        filename = filename % ','.join(str(i) for i in indices)
        if os.path.exists(filename):
            os.remove(filename)
            assert not os.path.exists(filename), f"{filename} mustn't exist"
        fp = open(filename, mode='wb')
        assert os.path.exists(filename), f"{filename} must exist"
        std.setitem(file, *indices, fp)
        return fp

    def cache_close(self):
        def close(file):
            for file in file:
                if isinstance(file, list):
                    for file in file:
                        file.close()
                else:
                    file.close()

        close(self._file_input)
        close(self._file_shape)
        close(self._file_index)

    def cache_batch(self, batch):
        for i, input in enumerate(self.to_numpy(batch)):
            if isinstance(input, tuple):
                for j, input in enumerate(input):
                    self.cache_input(i, j, input=input)
            else:
                self.cache_input(i, input=input)

    def cache_input(self, *indices, input=None):
        self.get_file(*indices, name='input', ext=input.dtype).write(input.tobytes())

        # record the index of the numpy data which may be of different sizes
        size = std.getitem(self._inputs_size, *indices, default=0)
        self.get_file(*indices, name='index', ext='uint64').write(numpy.array(size, dtype=numpy.uint64).tobytes())
        size += reduce(lambda x, y: x * y, input.shape)
        std.setitem(self._inputs_size, *indices, size)

        # record the shape of the numpy data
        input = numpy.array(input.shape, dtype=numpy.uint16)
        # assert all(s < 65536 for s in input)
        self.get_file(*indices, name='shape', ext='uint16').write(input.tobytes())

    def process(self, batch_size, **kwargs):
        with self:
            for batch in self.yield_from_batches(self.generator, batch_size, **kwargs):
                self.cache_batch(batch)

    def reverse(self):
        cache_path = self.cache_path + 'reverse/'
        this = MemoryMapDataset(self.padding, cache_path)
        with this:
            for index in reversed(range(len(self))):
                for i, file in enumerate(self._file_index):
                    if isinstance(file, list):
                        for j in range(len(file)):
                            this.cache_input(i, j, input=self.get_numpy(index, i, j))
                    else:
                        this.cache_input(i, input=self.get_numpy(index, i))

        self.cache_clear()
        this.create_memmap()
        return this


class MultiProcessorDataset(MemoryMapDataset):

    def __init__(self, padding, cache_path, generator, **kwargs):
        assert cache_path.endswith('/')
        if self.is_distributed:
            rank = torch.distributed.get_rank()
            world_size = torch.distributed.get_world_size()
            if world_size > 1: cache_path += '%d/' % rank
        else:
            rank = 0
            world_size = 1

        dataset = generator.dataset
        MemoryMapDataset.__init__(
            self,
            padding,
            cache_path,
            tqdm(
                std.array_merge((
                    generator(data)
                    for i, data in enumerate(dataset) if i % world_size == rank
                )),
                desc=f"load data at rank %{len(str(world_size))}d" % rank
            ),
            **kwargs
        )

    def merge_memmap(self, chunks):
        cache_path = self.cache_path + '../'
        world_size = torch.distributed.get_world_size()
        datasets = [None] * world_size
        for rank in range(world_size):
            dataset = MemoryMapDataset(self.padding, cache_path + str(rank) + '/')
            dataset.create_memmap()
            datasets[rank] = dataset
        assert len(datasets) == len(chunks)
        for num_chunks, dataset in zip(chunks, datasets):
            dataset.chunks = num_chunks
        odd_chunks, even_chunks = std.array_split(datasets, lambda data: data.chunks & 1)

        for i in range(1, len(odd_chunks), 2):
            odd_chunks[i] = odd_chunks[i].reverse()

        warnings.filterwarnings("ignore", category=ResourceWarning)
        with MemoryMapDataset(self.padding, cache_path) as self:
            offset = []
            for dataset in even_chunks + odd_chunks:
                assert isinstance(dataset._file_input, list) and dataset._file_input
                for i, file in enumerate(dataset._file_input):
                    if isinstance(file, list):
                        for j, file in enumerate(file):
                            self.get_file(i, j, name='input', ext=file.dtype).write(open(file.filename, 'rb').read())
                    else:
                        self.get_file(i, name='input', ext=file.dtype).write(open(file.filename, 'rb').read())

                assert isinstance(dataset._file_shape, list) and dataset._file_shape
                for i, file in enumerate(dataset._file_shape):
                    if isinstance(file, list):
                        for j, file in enumerate(file):
                            self.get_file(i, j, name='shape', ext=file.dtype).write(open(file.filename, 'rb').read())
                    else:
                        self.get_file(i, name='shape', ext=file.dtype).write(open(file.filename, 'rb').read())

                assert isinstance(dataset._file_index, list) and dataset._file_index
                for i, file in enumerate(dataset._file_index):
                    if isinstance(file, list):
                        for j, file in enumerate(file):
                            start = std.getitem(offset, i, j, default=0)
                            self.get_file(i, j, name='index', ext=file.dtype).write((file + start).tobytes())
                            std.setitem(offset, i, j, dataset._file_input[i][j].shape[0] + start)
                    else:
                        start = std.getitem(offset, i, default=0)
                        self.get_file(i, name='index', ext=file.dtype).write((file + start).tobytes())
                        std.setitem(offset, i, dataset._file_input[i].shape[0] + start)

                dataset.cache_clear()


class GeneratorDataset(DataSet):

    def __init__(self, generator, padding, **kwargs):
        super().__init__(padding, **kwargs)
        self.generator = generator
        try:
            self.dataset = generator.dataset
        except AttributeError:
            self.dataset = None

        self.size = math.ceil(generator.size / self.batch_size)
        self.refresh = False
        self.padding = padding

        self.chunk_size = kwargs.get('chunk_size')

        # since dataset is already distributed, there is no need to distribute again!
        if self.is_distributed:
            self.size //= self.world_size

        self.setup_iter()

    @property
    def kwargs(self):
        return {
            'data_parallel_size': self.__dict__.get('world_size', 1),
            'data_parallel_group': self.data_parallel_group,
            'data_parallel_rank': self.data_parallel_rank,
            'model_max_length': self.model_max_length
        }

    @computed
    def is_distributed(self):
        return not self.dataset and super().is_distributed

    def __getitem__(self, index):
        try:
            return next(self.iter)
        except StopIteration:
            self.setup_iter()
            raise IndexError
        except Exception as e:
            print(e)
            traceback.print_exc()
            raise e

    def __len__(self):
        return self.size

    def distribute(self, iter):
        if self.is_distributed and (world_size := self.world_size) > 1:
            data_parallel_rank = self.data_parallel_rank
            return (batch for i, batch in enumerate(iter) if i % world_size == data_parallel_rank)
        return iter

    def setup_iter(self):
        iter = self.generator(*self.args)
        if chunk_size := self.chunk_size:
            iter = self.yield_from_batches(iter, self.batch_size, chunk_size)
            iter = self.distribute(iter)
            iter = (self.collate_fn(batch) for batch in iter)
        else:
            iter = self.distribute(iter)

        self.iter = iter

    def shuffle(self):
        if self.dataset:
            self.dataset.shuffle()

    @property
    def args(self):
        dataset = self.dataset
        return (dataset,) if dataset else ()


class DataInstance:

    def __init__(self, *inputs, labels=None, **kwargs):
        if len(inputs) == 1:
            inputs, = inputs
        if labels is None:
            self.args = inputs,
        else:
            self.args = inputs, labels

        for key, value in kwargs.items():
            setattr(self, key, value)

    @property
    def inputs(self):
        return self.args[0]

    @inputs.setter
    def inputs(self, inputs):
        if len(self.args) == 2:
            self.args = inputs, self.labels
        else:
            self.args = inputs, *self.labels

    @property
    def labels(self):
        if len(self.args) == 2:
            return self.args[1]
        return self.args[1:]

    @labels.setter
    def labels(self, labels):
        if isinstance(labels, tuple):
            self.args = self.inputs, *labels
        else:
            self.args = self.inputs, labels

    def __getitem__(self, index):
        return self.args[index]

    def __len__(self):
        return len(self.args)

    @classmethod
    def max_seq_length(cls, batches):
        if isinstance(batches[0], list):
            return cls.max_seq_length([Object(seq_length=cls.max_seq_length(batches)) for batches in batches])

        max_seq_length = [*batches[0].seq_length]
        for i, seq_length in enumerate(max_seq_length):
            if isinstance(seq_length, tuple):
                max_seq_length[i] = [*seq_length]

        for data in batches:
            seq_length = data.seq_length
            for i, length in enumerate(seq_length):
                if isinstance(length, tuple):
                    for j, length in enumerate(length):
                        if length and length > max_seq_length[i][j]:
                            max_seq_length[i][j] = length
                elif length and length > max_seq_length[i]:
                    max_seq_length[i] = length

        for i, seq_length in enumerate(max_seq_length):
            if isinstance(seq_length, list):
                max_seq_length[i] = tuple(seq_length)
        return tuple(max_seq_length)

    @classmethod
    def get_seq_length(cls, args):
        if isinstance(args, list):
            # for multi-dimentional inputs, only consider the last dimension of the input.
            return get_tensor_shape(args, 1) if isinstance(args[0], list) else len(args)

    @computed
    def seq_length(self):
        return tuple(
            tuple(
                self.get_seq_length(args)
                for args in args
            ) if isinstance(args, tuple) else \
                self.get_seq_length(args)
            for args in self.args
        )

    @classmethod
    def adjust_seq_length(cls, inputs, padding, seq_length):
        if isinstance(inputs[0], list):
            for inputs in inputs:
                cls.adjust_seq_length(inputs, padding, seq_length)
        elif (length := len(inputs)) != seq_length:
            assert length < seq_length
            zeros = [padding.pad_token_id] * (seq_length - length)
            if padding.__name__ == 'padding_left':
                new_input = zeros + inputs
                inputs.clear()
                inputs.extend(new_input)
            else:
                inputs += zeros

    def set_seq_length(self, seq_length, padding):
        hit = False
        for i, (self_seq_length, seq_length) in enumerate(zip(self.seq_length, seq_length)):
            padding_i = padding[i]
            if isinstance(seq_length, tuple):
                for j, (self_seq_length, seq_length) in enumerate(zip(self_seq_length, seq_length)):
                    if self_seq_length != seq_length:
                        assert self_seq_length < seq_length
                        hit = True
                        self.adjust_seq_length(
                            self.args[i][j],
                            padding_i[j] if isinstance(padding_i, tuple) else padding_i,
                            seq_length
                        )

            elif self_seq_length != seq_length:
                assert self_seq_length < seq_length
                hit = True
                self.adjust_seq_length(
                    self.args[i],
                    padding_i,
                    seq_length
                )
        if hit:
            del self.__dict__['seq_length']  # the cache information becomes stale

    def memory_size(self, batch_size=1):
        return self.memory_allocated(self.seq_length, batch_size)

    batch_size_exponent = 1.3  # used to penalize large batch-size
    seq_length_exponent = 1.2  # not quadratic scaling due to flash-attention-2
    def estimate_batch_size(self, max_batch_memory):
        # http://www.lemma.cn/py/?module=Algebra.Pow.eq.Mul.of.Eq
        return (max_batch_memory / self.memory_allocated(self.seq_length)) ** (1 / self.batch_size_exponent)

    def max_memory_allocated(self, model_max_length, batch_size):
        seq_length = self.seq_length
        return self.memory_allocated(
            tuple(
                tuple(
                    model_max_length if length else length
                    for length in seq_length
                ) if isinstance(seq_length, tuple) else \
                    model_max_length if seq_length else \
                        seq_length 
                for seq_length in seq_length
            ),
            batch_size
        )

    @classmethod
    def memory_allocated(cls, seq_lengths, batch_size=1):
        seq_length = []
        for length in seq_lengths:
            if isinstance(length, tuple):
                for length in length:
                    if length:
                        seq_length.append(length)
            elif length:
                seq_length.append(length)
        seq_length = sum(seq_length) / len(seq_length)
        return seq_length ** cls.seq_length_exponent * batch_size ** cls.batch_size_exponent


    class SequenceClassification:

        def __init__(self, text, text_pair=None, label=None, **kwargs):
            self.text = text
            self.text_pair = text_pair
            self.label = label
            for key, value in kwargs.items():
                setattr(self, key, value)

        def __call__(self, tokenizer, **kwargs):
            model_max_length = tokenizer.model_max_length
            encoded_inputs = tokenizer(text=self.text, text_pair=self.text_pair)
            input_ids = encoded_inputs["input_ids"]
            attention_mask = encoded_inputs["attention_mask"]
            token_type_ids = None if self.text_pair is None else encoded_inputs.get("token_type_ids")

            if len(input_ids) > model_max_length:
                eos_token_id = input_ids[-1]
                if kwargs.get('split'):
                    bos_token_id = input_ids[0]
                    input_ids = input_ids[1:-1]
                    attention_mask = attention_mask[1:-1]
                    if token_type_ids:
                        token_type_ids_start = token_type_ids[0]
                        token_type_ids_end = token_type_ids[-1]
                        token_type_ids = token_type_ids[1:-1]

                    [*input_ids] = std.batches(input_ids, model_max_length - 2)
                    [*attention_mask] = std.batches(attention_mask, model_max_length - 2)
                    if token_type_ids:
                        [*token_type_ids] = std.batches(token_type_ids, model_max_length - 2)
                    else:
                        token_type_ids = [None] * len(input_ids)

                    for input_ids, attention_mask, token_type_ids in zip(input_ids, attention_mask, token_type_ids):
                        args = [[bos_token_id] + input_ids + [eos_token_id], [1] + attention_mask + [1]]
                        if token_type_ids is not None:
                            args.append([token_type_ids_start] + token_type_ids + [token_type_ids_end])
                        yield DataInstance(*args, labels=self.label)
                    return
                else:
                    input_ids = input_ids[:model_max_length - 1] + [eos_token_id]
                    if token_type_ids:
                        token_type_ids = token_type_ids[:model_max_length - 1] + [token_type_ids[-1]]
                    attention_mask = attention_mask[:model_max_length - 1] + [attention_mask[-1]]

            args = [input_ids, attention_mask]
            if token_type_ids is not None:
                args.append(token_type_ids)
            yield DataInstance(*args, labels=self.label)


    class CausalLM:
        def __init__(self, inputs, labels, **kwargs):
            self.inputs = inputs
            self.labels = labels
            for key, value in kwargs.items():
                setattr(self, key, value)
            self.__slots__ = tuple(kwargs.keys())

        def encode(self, tokenizer):
            inputs = self.inputs
            if getattr(tokenizer, 'do_lower_case', None):
                inputs = [[t.lower() for t in t] for t in inputs] if isinstance(inputs, list) else inputs.lower()

            messages = []
            match inputs:
                case str():
                    ...
                case [*history, {"role": "user", "content": inputs}]:
                    messages.extend(history)
                case _:
                    raise ValueError("inputs should be a list of dictionaries")
            if tokenizer.apply_chat_template:
                messages.append({"role": 'user', "content": inputs})
                inputs = tokenizer.apply_chat_template(messages, **tokenizer.extra_kwargs)
            inputs = tokenizer.encode(inputs, add_special_tokens=False)
            if tokenizer.pad_token_id in inputs:
                print(f"tokenizer.pad_token = {tokenizer.pad_token} exists in the inputs:\n{self.inputs}")
                return
            generation_prompt_ids = tokenizer.generation_prompt_ids
            inputs += generation_prompt_ids
            if len(inputs) < (model_max_length := tokenizer.model_max_length):
                if labels := self.encode_labels(tokenizer):
                    assert not generation_prompt_ids or labels[:len(generation_prompt_ids)] != generation_prompt_ids
                    dialog = self.apply_chat_template(tokenizer)
                    assert dialog == inputs + labels, f'''
dialog = {dialog}
inputs + labels = {inputs + labels}
'''
                    if (diff := model_max_length - len(inputs)) < len(labels):
                        labels = labels[:diff]
                    assert len(inputs) + len(labels) <= model_max_length
                    return inputs, labels
                return inputs

        def apply_chat_template(self, tokenizer):
            messages = []
            if isinstance(self.inputs, list):
                messages.extend(self.inputs)
            else:
                messages.append({'role': 'user', 'content': self.inputs})
            messages.append({'role': 'assistant', 'content': self.labels})
            text = tokenizer.apply_chat_template(messages, **tokenizer.extra_kwargs)
            if text.endswith(sep := tokenizer.sep_after_assistant):
                text = text[:-len(sep)]
            return tokenizer.encode(text)

        def encode_labeled_text(self, labels, tokenizer):
            if getattr(tokenizer, 'do_lower_case', None):
                labels = labels.lower()
            try:
                labels = tokenizer.apply_chat_template(
                    [
                        {"role": 'user', "content": '${user.content}'},
                        {"role": 'assistant', "content": labels}
                    ],
                    **tokenizer.extra_kwargs
                )
            except Exception as e:
                print(e)
                print(f'inputs = {self.inputs}\nlabels = {labels}')
                return
            prefix = tokenizer.bos_bou_up_eou_eod + tokenizer.generation_prompt
            assert labels.startswith(prefix)
            labels = labels[len(prefix):]
            if labels.endswith(sep := tokenizer.sep_after_assistant):
                labels = labels[:-len(sep)]
            labels = tokenizer.encode(labels, add_special_tokens=False)
            assert tokenizer.pad_token_id not in labels, f"tokenizer.pad_token = {tokenizer.pad_token} exists in the labels:\n{self.labels}"
            # for BertTokenizer, add to tokenizer_config.json:
            # "eos_token": "[SEP]", "bos_token": "[CLS]" 
            return labels

        def encode_labels(self, tokenizer):
            if labels := self.labels:
                if isinstance(labels, list):
                    return [self.encode_labeled_text(labels, tokenizer) for labels in labels]
                return self.encode_labeled_text(labels, tokenizer)

        @computed
        def slots_dict(self):
            return {key: getattr(self, key) for key in self.__slots__}

        def __call__(self, tokenizer):
            if not self.labels:
                print("labels to the following inputs shouldn't be null:\n", inputs)
                return

            if (args := self.encode(tokenizer)) and len(args) == 2:
                inputs, labels = args
                input_ids = inputs + labels[:-1]
                # megatron doesn't support -100 as the pad token
                labels = [tokenizer.pad_token_id] * (len(inputs) - 1) + labels if inputs else labels[1:]
                assert labels, "labels shouldn't be empty"
                yield DataInstance(input_ids, labels=labels, **self.slots_dict)


    class CausalLMDialog(CausalLM):
        def __init__(self, messages, tools, **kwargs):
            self.messages = messages
            self.tools = tools
            for key, value in kwargs.items():
                setattr(self, key, value)
            self.__slots__ = tuple(kwargs.keys())

        def __call__(self, tokenizer):
            slots_dict = self.slots_dict
            messages = self.messages
            tools = self.tools
            segments = []
            losses = []
            tool_responses = []
            sep = tokenizer.sep_after_assistant
            if bos := tokenizer.begin_of_sequence:
                segments.append(bos)
                losses.append(False)
            boa = tokenizer.begin_of_assistant
            BOC = tokenizer.begin_of_tool_calls
            EOC = tokenizer.end_of_tool_calls
            closing_think_block = tokenizer.closing_think_block
            for i, message in enumerate(messages):
                content = message.get('content')
                match message['role']:
                    case 'user':
                        if tokenizer.lstrip_user_content:
                            content = content.lstrip()
                        if tokenizer.rstrip_user_content:
                            content = content.rstrip()
                        segments.append(tokenizer.begin_of_user + content + tokenizer.end_of_user)
                        losses.append(False)
                    case 'assistant':
                        if tokenizer.lstrip_assistant_content:
                            content = content.lstrip()
                        if tokenizer.rstrip_assistant_content:
                            content = content.rstrip()
                        if closing_think_block:
                            if messages[i - 1]['role'] != 'tool':
                                segments.append(boa)
                                losses.append(False)
                            if i < len(messages) - 1:
                                segments.append(closing_think_block)
                                losses.append(False)
                        else:
                            segments.append(boa)
                            losses.append(False)
                        if content:
                            match loss_mask := message.get('loss_mask'):
                                case None | True:
                                    segments.append(content)
                                    losses.append(True)
                                case False:
                                    segments.append(content)
                                    losses.append(False)
                                case list():
                                    assert content == message['content'], "indices of content might not be corrected since the content has been stripped"
                                    start = 0
                                    for slice in loss_mask:
                                        if start < slice['start']:
                                            segments.append(content[start: slice['start']])
                                            losses.append(False)
                                        segments.append(content[slice['start']: slice['stop']])
                                        losses.append(True)
                                        start = slice['stop']
                                    if start < len(content):
                                        segments.append(content[start:])
                                        losses.append(False)
                                case _:
                                    raise Exception(f"unexpected loss_mask: {loss_mask}")
                        if tool_calls := message.get('tool_calls'):
                            if content:
                                segments.append(tokenizer.sep_between_tool_calls)
                                losses.append(True)
                            if BOC:
                                segments.append(BOC)
                                losses.append(True)
                            for i, tool_call in enumerate(tool_calls):
                                segment = tokenizer.format_tool_call(tool_call)
                                if i:
                                    segment += tokenizer.sep_between_tool_calls
                                segments.append(segment)
                                losses.append(True)
                            if EOC:
                                segments.append(EOC)
                                losses.append(True)
                        if sep:
                            segments.append(tokenizer.eos_token)
                            losses.append(True)
                            segments.append(sep)
                            losses.append(False)
                        else:
                            segments.append(tokenizer.end_of_assistant)
                            losses.append(True)
                    case 'system':
                        if tokenizer.lstrip_system_content:
                            content = content.lstrip()
                        if tokenizer.rstrip_system_content:
                            content = content.rstrip()
                        if tools:
                            tool_prompt = tokenizer.format_tool_prompt(tools)
                            if tokenizer.tools_before_system:
                                if content:
                                    content = tool_prompt + content
                                else:
                                    content = tool_prompt.rstrip()
                            else:
                                content += tool_prompt
                        segments.append(tokenizer.begin_of_system + content + tokenizer.end_of_system)
                        losses.append(False)
                    case 'tool':
                        assert i
                        tool_responses.append(tokenizer.format_tool_response(content))
                        if i + 1 == len(messages) or messages[i + 1]['role'] != 'tool':
                            # is the last tool response
                            segments.append(tokenizer.begin_of_tool + tokenizer.sep_between_tool_responses.join(tool_responses) + tokenizer.end_of_tool)
                            losses.append(False)
                            tool_responses.clear()
                    case _:
                        raise Exception(f"unexpected role: {message['role']}")
            assert len(segments) == len(losses)
            text_segmented = ''.join(segments)
            text_chat_template = tokenizer.apply_chat_template(messages, tools=tools, **tokenizer.extra_kwargs)
            if (bor := tokenizer.begin_of_reasoning) and text_chat_template.endswith(boa_bor := boa + bor):
                text_chat_template = text_chat_template[:-len(boa_bor)]
            assert text_segmented == text_chat_template, f'unmatched tokenization ({slots_dict}): \n{text_segmented}\n\n{text_chat_template}'
            while True:
                if losses:
                    if losses[-1]:
                        break
                    segments.pop()
                    losses.pop()
                else:
                    print(f"data with {slots_dict} has no training labels")
                    return
            input_ids = []
            labels = []
            for segment, loss in zip(segments, losses):
                segment_ids = tokenizer.encode(segment, add_special_tokens=False)
                if tokenizer.pad_token_id in segment_ids:
                    print(f"tokenizer.pad_token = {tokenizer.pad_token} exists in the inputs({slots_dict}):\n{segment}")
                    return
                input_ids.extend(segment_ids)
                labels.extend(segment_ids if loss else [tokenizer.pad_token_id] * len(segment_ids))
            if len(input_ids) <= tokenizer.model_max_length:
                input_ids = input_ids[:-1]
                labels = labels[1:]
                if any(id != tokenizer.pad_token_id for id in labels):
                    assert len(input_ids) == len(labels)
                    yield DataInstance(input_ids, labels=labels, **slots_dict)
                else:
                    print(f"data with {slots_dict} has all labels set to {tokenizer.pad_token_id}")


class RankListInstance:

    task = 'reward'

    def __init__(self, prompt=None, answer=(), messages=None, padding_left=False, truncate=False, verbose_bias=False, **kwargs):
        if messages:
            # for dialog
            if messages[-1]['role'] == 'assistant':
                answer = [messages[-1]['content']]
                messages.pop()
            prompt = messages

        if isinstance(answer, str):
            answer = json.loads(answer)
        if not kwargs.get('reward', None):
            for i in range(len(answer)):
                if isinstance(answer[i], str):
                    answer[i] = [answer[i]]

        self.answer = answer
        self.padding_left = padding_left
        self.prompt = prompt
        self.truncate = truncate
        self.verbose_bias = verbose_bias

        for key, value in kwargs.items():
            setattr(self, key, value)

    def preprocess_answer(self, answer, tokenizer):
        is_ranking = isinstance(answer[0], list)
        answer = [
            DataInstance.CausalLM(None, answer).encode_labels(tokenizer)
            for answer in answer
        ]
        if is_ranking and len(answer) > 1:
            result = []
            for i in range(1, len(answer)):
                for j in range(i):
                    for chosen in answer[j]:
                        for rejected in answer[i]:
                            result.append([chosen, rejected])

            return result
        return answer

    def preprocess_prompt(self, tokenizer):
        return DataInstance.CausalLM(self.prompt, None).encode(tokenizer)

    @property
    def url(self):
        # replacement regex: ^(?!http).*\n
        return f"http://localhost/label/query.php?from[corpus]={self.task}&id={self.id}"

    def yield_from_answers(self, tokenizer):
        if (prompt := self.preprocess_prompt(tokenizer)) is None:
            print(self.url)
            return

        try:
            answer = self.preprocess_answer(self.answer, tokenizer)
        except Exception as e:
            print(e)
            traceback.print_exc()
            print(self.url)
            return

        # print(tokenizer.decode(prompt + answer[0][0]))
        yield from self.convert_pairs(
            prompt,
            answer,
            tokenizer.model_max_length
        )

    def convert_pairs(self, prompt, answer, model_max_length):
        weight = sqrt(1 / len(answer)) if isinstance(answer[0][0], list) else None
        for answer in answer:
            if answer:
                yield from self.convert_pair(prompt, answer, model_max_length, weight)
            else:
                print("answer is empty:")
                print(self.url)

    def convert_instance(self, prompt, answer, model_max_length, weight=None):
        input_ids = prompt + answer
        if len(input_ids) > model_max_length:
            if not self.truncate:
                message = f'max_length exceeded, seq_length = {len(input_ids)}, skipping'
                if torch.distributed.is_initialized():
                    rank = torch.distributed.get_rank()
                    message += ', (rank = %d)' % rank
                print(message)
                # print("prompt =", self.prompt)
                print(self.url)
                return

            input_ids = input_ids[:model_max_length]
            answer = input_ids[len(prompt):]

        if self.padding_left:
            inputs = prompt, answer
        else:
            inputs = input_ids,
        yield DataInstance(*inputs, labels=weight)

    def convert_pair(self, prompt, answer, model_max_length, weight):
        if weight:
            data = [obj for answer in answer for obj in self.convert_instance(prompt, answer, model_max_length, weight)]
            size = len(data)
            if size == len(answer):
                if size == 2:
                    # for pairwise training
                    accepted, rejected = data
                    if self.padding_left:
                        prompt, answer = accepted.inputs
                        _prompt, _answer = rejected.inputs
                        assert prompt == _prompt
                        yield DataInstance(
                            prompt, 
                            [answer, _answer],
                            labels=accepted.labels
                        )
                    else:
                        labels = accepted.labels
                        if self.verbose_bias:
                            accepted_answer_length = len(accepted.inputs) - len(prompt)
                            rejected_answer_length = len(rejected.inputs) - len(prompt)
                            verbose_bias = 1 - max(accepted_answer_length - rejected_answer_length, 0) / accepted_answer_length
                            labels *= verbose_bias
                        yield DataInstance(
                            [accepted.inputs, rejected.inputs], # input_ids
                            labels=labels
                        )
                elif size == 1:
                    # for inference only
                    data, = data
                    yield DataInstance(
                        [data.inputs], # input_ids
                        labels=data.labels
                    )
        else:
            yield from self.convert_instance(
                prompt,
                answer,
                model_max_length
            )