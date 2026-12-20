import torch, os
from safetensors import safe_open
from patch.meta import computed, prod

class FragmentTensor:

    def __init__(self, shape):
        if isinstance(shape, list):
            shape = tuple(shape)
        self.shape = shape

    def view(self, *shape):
        return ViewTensor(self, shape)

    def reshape(self, *shape):
        return ReshapeTensor(self, shape)

    def transpose(self, *axis):
        return TransposeTensor(self, axis)

    @property
    def T(self):
        length = len(self.shape)
        return self.transpose(length - 1, length - 2)

    def unsqueeze(self, axis):
        return UnsqueezeTensor(self, axis)

    def split(self, split_size_or_sections, dim):
        return self.cpu().split(split_size_or_sections, dim)

    def log_softmax(self, dim, dtype=None):
        return LogSoftmaxTensor(self, dim, dtype)

    def repeat_interleave(self, dim, dtype=None):
        return RepeatInterleaveTensor(self, dim, dtype)

    def gather(self, dim, index):
        return self.cpu().gather(dim, index)

    def __getitem__(self, key):
        return GetItemTensor(self, key)

    def contiguous(self):
        return ContiguousTensor(self)

    def generator(self):
        tensor = self.cpu()
        key = self.key
        for i in range(self.shape[0]):
            yield FileTensor(key + '.' + str(i), tensor[i])

    def __iter__(self):
        return iter(self.generator())

    def cuda(self):
        return self.to('cuda')

    def cpu(self):
        return self.to('cpu')

    def __len__(self):
        return self.shape[0]

class FileTensor(FragmentTensor):

    dirname = '.'
    def __new__(cls, key, value):
        if isinstance(value, torch.Tensor):
            return object.__new__(cls)
        assert isinstance(value, SafeTensors)
        return value[key]

    def __init__(self, key, value):
        super().__init__(value.shape)
        self.key = key
        file = self.file
        assert not os.path.exists(file), f'''
{file} already exists!
possible solution:
ls {(path := os.path.dirname(file) + '/*layer*')}
rm {path}'''
        torch.save(value, file)

    @computed
    def file(self):
        return os.path.join(self.dirname, self.key)

    def to(self, device):
        return self.load(self.file, device)

    @staticmethod
    def load(file, device='cpu'):
        return torch.load(file, map_location=device, weights_only=True)

    def __del__(self):
        os.remove(self.file)


class GetItemTensor(FragmentTensor):
    @staticmethod
    def ceil(start, stop, step):
        return max(
            0,
            (stop - start + step - 1) // step if step > 0 else (start - stop - step - 1) // -step
        )

    def __init__(self, tensor, index):
        match index:
            case int():
                shape = tensor.shape[1:]
            case slice():
                # http://www.lemma.cn/py/?module=Tensor.Stack.Range.simp
                shape = (self.ceil(*index.indices(tensor.shape[0])),) + tensor.shape[1:]
            case tuple():
                [*shape] = tensor.shape
                deleteIndices = set()
                for k, i in enumerate(index):
                    if isinstance(i, int):
                        deleteIndices.add(k)
                    else:
                        assert isinstance(i, slice)
                        shape[k] = self.ceil(*i.indices(shape[k]))
                if deleteIndices:
                    shape = tuple(s for k, s in enumerate(shape) if k not in deleteIndices)
            case _:
                raise Exception(f'index = {index} is not supported!')
        super().__init__(shape)
        self.index = index
        self.tensor = tensor

    def to(self, device):
        if isinstance(tensor := self.tensor, StackTensor):
            return StackTensor(tensor.tensor[self.index]).to(device)
        return tensor.to(device)[self.index]

    def __truediv__(self, other):
        assert isinstance(other, float)
        return self.to('cpu') / other

    @property
    def key(self):
        return self.tensor.key + f'.{self.index}'


class ContiguousTensor(FragmentTensor):

    def __init__(self, tensor):
        super().__init__(tensor.shape)
        self.tensor = tensor

    def to(self, device):
        return self.tensor.to(device).contiguous()

    @property
    def key(self):
        return self.tensor.key

class ReshapeTensor(FragmentTensor):

    def __init__(self, tensor, shape):
        if -1 in shape:
            size = prod(tensor.shape)
            if isinstance(shape, tuple):
                shape = list(shape)
            shape[shape.index(-1)] = size // -prod(shape)
            assert prod(shape) == size
        super().__init__(shape)
        self.tensor = tensor

    def to(self, device):
        return self.tensor.to(device).reshape(*self.shape)

    @property
    def key(self):
        return self.tensor.key

class ViewTensor(ReshapeTensor):
    def to(self, device):
        return self.tensor.to(device).view(*self.shape)

class TransposeTensor(FragmentTensor):

    def __init__(self, tensor, axis):
        [*shape] = tensor.shape
        _from, to = axis
        shape[_from], shape[to] = shape[to], shape[_from]
        super().__init__(shape)
        self.axis = axis
        self.tensor = tensor

    def to(self, device):
        return self.tensor.to(device).transpose(*self.axis)

    @property
    def key(self):
        return self.tensor.key


class UnsqueezeTensor(FragmentTensor):

    def __init__(self, tensor, axis):
        [*shape] = tensor.shape
        if axis < 0:
            axis += len(shape) + 1
        shape.insert(axis, 1)
        super().__init__(shape)
        self.axis = axis
        self.tensor = tensor

    def to(self, device):
        return self.tensor.to(device).unsqueeze(self.axis)

    @property
    def key(self):
        return self.tensor.key


# equivalent to torch.concat([...], dim=0)
class VStackTensor(FragmentTensor):

    def __init__(self, tensor):
        s0 = 0
        size = 0
        for t in tensor:
            shape = t.shape
            s0 += shape[0]
            size += prod(shape)
        shape = (s0, *tensor[0].shape[1:])
        assert prod(shape) == size
        super().__init__(shape)
        self.tensor = tensor

    def to(self, device):
        return torch.vstack([file.to(device) for file in self.tensor])

    @property
    def key(self):
        return self.tensor[0].key + '.stack'


class StackTensor(FragmentTensor):

    def __init__(self, tensor):
        super().__init__((len(tensor), *tensor[0].shape))
        self.tensor = tensor

    def to(self, device):
        return torch.stack([file.to(device) for file in self.tensor])

class LogSoftmaxTensor(FragmentTensor):
    def __init__(self, tensor, dim, dtype=None):
        super().__init__(tensor.shape)
        self.tensor = tensor
        self.dim = dim
        self.dtype = dtype

    def to(self, device):
        return self.tensor.to(device).log_softmax(self.dim, self.dtype)

class RepeatInterleaveTensor(FragmentTensor):
    def __init__(self, tensor, repeat, dim):
        [*shape] = tensor.shape
        shape[dim] *= repeat
        super().__init__(shape)
        self.tensor = tensor
        self.repeat = repeat
        self.dim = dim

    def to(self, device):
        return self.tensor.to(device).repeat_interleave(self.repeat, self.dim)


class SafeTensor(FragmentTensor):
    def __init__(self, file, key, shape):
        super().__init__(shape)
        self.file = file
        self.key = key
        self.shape = shape

    def to(self, device):
        with safe_open(self.file, "pt", device) as f:
            return f.get_tensor(self.key)

class SafeTensors:
    def __init__(self, file):
        self.file = file
        if not file.endswith(".safetensors"):
            raise ValueError(f"{file} is not a .safetensors file")

        with safe_open(file, "pt") as f:
            metadata = f.metadata()
            # Check format of the archive
            if metadata.get("format") not in ["pt", "tf", "flax"]:
                raise OSError(
                    f"The safetensors archive passed at {file} does not contain the valid metadata. Make sure you save your model with the `save_pretrained` method."
                )

    def __getitem__(self, key):
        with safe_open(self.file, "pt") as f:
            return SafeTensor(self.file, key, f.get_slice(key).get_shape())

    def to_dict(self):
        with safe_open(self.file, "pt") as f:
            return {key : self[key] for key in f.keys()}

    def items(self):
        with safe_open(self.file, "pt") as f:
            for key in f.keys():
                yield key, self
