import os, json, numpy, torch, time, inspect, traceback, sys, functools, shutil, copy, std, warnings
from datetime import timedelta
from collections import defaultdict, OrderedDict
from tqdm import tqdm
from argparse import Namespace
from torch.nn import Linear, functional, parallel

from transformers import AutoTokenizer, AutoModelForSequenceClassification, AutoModelForCausalLM, AutoConfig
from transformers.optimization import get_scheduler
from transformers.trainer_utils import set_seed, enable_full_determinism
from transformers.utils import CONFIG_NAME, GENERATION_CONFIG_NAME, is_flash_attn_2_available
from transformers.tokenization_utils_base import VERY_LARGE_INTEGER

from patch import __set__
from std import computed, Object
from std.data import padding_left, padding as padding_right, create_memmap
from std.file import Text, mkdir
from std.plot import print_jsonl
from std.format import *

from . import *
from .cuda import to_device
from .data import DataInstance, DataLoader


class PatchModel(DistributedModule, metaclass=ModelFactory):

    debug = False
    lr = 2e-5
    weight_decay = 0.01
    num_microbatches = 2

    num_warmup_steps = 100
    lr_decay_style = 'cosine'
    save_model_steps = 0

    epochs = 2
    batch_size = 1.0

    chunk_size = 10000

    patience = 3  # tolerance for number of epochs used in early stopping if stuck into a plateau
    cpfs = True  # whether to use Cloud Parallel File Storage
    criteria_key = 'accuracy'

    def __init__(self, pretrained_model, model_path=None):
        """
        Args:
            pretrained_model (str): path of the pretrained model
            model_path (str): path of the training model
        """
        self.model_path = model_path
        self.pretrained_model = pretrained_model

    @property
    def padding(self):
        return self.padding_input, self.padding_label

    @property
    def padding_input(self):
        return self.padding_func(self.tokenizer.pad_token_id)

    def padding_func(self, pad_token_id, padding_size=1, **kwargs):
        padding_zeros = padding_right if padding_size > 0 else padding_left
        if pad_token_id:
            def padding_func(data):
                return padding_zeros(data, pad_token_id, dtype=numpy.int64)
        else:
            padding_func = padding_zeros

        if tensor_model_parallel_size := kwargs.get('tensor_model_parallel_size', self.args.tensor_model_parallel_size):
            tensor_model_parallel_size *= self.args.context_parallel_size
            def padding(data):
                data = padding_func(data)
                *batch_size, seq_length = data.shape
                if batch_size and (rem := seq_length % tensor_model_parallel_size):
                    batch_size.append(tensor_model_parallel_size - rem)
                    data = concatenate(
                        data,
                        self.numpy_zeros(batch_size, dtype=data.dtype),
                    )
                return data

            if padding_size > 0:
                def concatenate(input, zeros):
                    return numpy.concatenate([input, zeros], -1)
            else:
                def concatenate(input, zeros):
                    return numpy.concatenate([zeros, input], -1)
        else:
            padding = padding_func

        if self.expert_model_parallel_size > 1:
            # the values of pad_token_id and __name__ will be used in patch.data.DataInstance.adjust_seq_length
            padding.pad_token_id = pad_token_id
            if padding_size < 0:
                padding.__name__ = 'padding_left'

        return padding

    def padding_label(self, data):
        def is_integer(data):
            if isinstance(data, (tuple, list)):
                return all(is_integer(d) for d in data)
            return isinstance(data, (int, bool))

        if is_integer(data):
            return padding_right(data, self.tokenizer.pad_token_id, dtype=numpy.int64)
        return padding_right(data)

    def print_history(self):
        if self.is_checkpointing_rank:
            print('training history:')
            print_jsonl(self.history)
            args = self.args
            rest = () if args.local_rank is None else ('at rank: %d' % args.local_rank,)
            print("printed at", datetime.now().strftime('%Y-%m-%d %H:%M:%S'), *rest)

    @computed
    def metrics(self):
        if hasattr(self, 'loss'):
            loss = self.loss
            accuracy = self.accuracy
        else:
            output_layer = [layer for layer in self.model.layers if hasattr(layer, 'loss')]
            if not output_layer:
                output_layer = self.model
            elif len(output_layer) == 1:
                output_layer, = output_layer

            if isinstance(output_layer, list):
                loss = [layer.loss for layer in output_layer]
                accuracy = [layer.accuracy for layer in output_layer]
            else:
                loss = output_layer.loss
                accuracy = output_layer.accuracy

        return Object(loss=loss, accuracy=accuracy)

    @property
    def loss(self):
        return self.metrics['loss']

    @property
    def accuracy(self):
        return self.metrics['accuracy']

    def forward(self, *args, **kwargs):
        return self.model.forward(*args, **kwargs).logits

    def gradient_checkpointing_enable(self):
        self.model.gradient_checkpointing_enable()

    @property
    def training(self):
        return self.model.training

    @training.setter
    def training(self, training):
        if training:
            self.model.train()
        else:
            self.model.eval()

    def init_distributed(self):
        # https://pytorch.org/docs/stable/elastic/run.html
        args, kwargs = self.args, self.kwargs
        args.rank = os.getenv('RANK')
        if args.rank is not None:
            args.rank = int(args.rank)
        args.world_size = int(os.getenv("WORLD_SIZE", 1))
        args.master_addr = os.getenv("MASTER_ADDR")
        args.local_rank = int(os.getenv("LOCAL_RANK", 0))
        self.set_random_seed()
        if args.master_addr and torch.cuda.is_available() and not torch.distributed.is_initialized():
            device_count = torch.cuda.device_count()
            # Manually set the device ids.
            if device_count > 0:
                device = args.rank % device_count
                assert args.local_rank == device, "expected local-rank to be the same as rank % device-count."
                torch.cuda.set_device(device)
            # Call the init process
            args.distributed_timeout_minutes = kwargs.pop('distributed_timeout_minutes', 60)
            # https://github.com/NVIDIA/Megatron-LM/blob/f0edd1c9bde2ecb85caebe9e23e906dd90501b82/megatron/training/initialize.py#L336
            torch.distributed.init_process_group(
                backend=kwargs.pop('distributed_backend', 'nccl'),
                world_size=args.world_size,
                rank=args.rank,
                timeout=timedelta(minutes=args.distributed_timeout_minutes)
            )

    def setup(self):
        """Setup hyperparameters for training/testing, and make necessary preparation for pipelining."""
        args, kwargs = self.args, self.kwargs
        args.batch_size = kwargs.pop('batch_size', self.batch_size)
        args.optimizer = kwargs.pop('optimizer', None)

        if training := self.training:
            args.epochs = kwargs.pop('epochs', self.epochs)
            if not args.rank:
                print(f'batch_size = {args.batch_size}')
                print(f'epochs = {args.epochs}')
            args.lr = kwargs.pop('lr', self.lr)

            args.weight_decay = kwargs.pop('weight_decay', self.weight_decay)
            args.save_model_steps = kwargs.pop('save_model_steps', self.save_model_steps)
            self.num_warmup_steps = kwargs.pop('num_warmup_steps', self.__class__.num_warmup_steps)
            args.lr_decay_style = kwargs.pop('lr_decay_style', self.lr_decay_style)
        else:
            args.epochs = 1
            args.save_model_steps = 0
            args.lora_rank = 0

        args.num_microbatches = kwargs.pop('num_microbatches', self.num_microbatches) if training or args.tensor_model_parallel_size else 1
        if training:
            args.disable_dropout = kwargs.pop('disable_dropout', True)
            args.gradient_checkpointing = kwargs.pop('gradient_checkpointing', False) # Enable HF gradient checkpointing for model.
            match args.optimizer:
                case 'adamw':
                    from torch.optim import AdamW as Optimizer
                case 'lion':
                    from .optimizer import Lion as Optimizer
                case 'sgd':
                    from torch.optim import SGD as Optimizer
                case 'adam':
                    from torch.optim import Adam as Optimizer
                case _:
                    args.offload = kwargs.pop('offload', False)
                    if args.offload:
                        from deepspeed.ops.adam import DeepSpeedCPUAdam as Optimizer
                    elif self.is_generative:
                        from .optimizer import Lion as Optimizer
                    else:
                        from torch.optim import AdamW as Optimizer
            from .lora import setup_lora_config, convert_model_to_lora
            if setup_lora_config(args, kwargs):
                convert_model_to_lora(self.model, args)

            optimizer = Optimizer(self.grouped_parameters, args.lr, weight_decay=args.weight_decay)
            self.optimizer = optimizer

            lr_scheduler = get_scheduler(
                name=args.lr_decay_style,
                optimizer=optimizer,
                num_warmup_steps=self.num_warmup_steps,
                num_training_steps=10000  # provide a temporary value
            )

        if device := kwargs.pop('device', None):
            if isinstance(device, str):
                device = torch.device(device)
        elif self.is_distributed:
            device = torch.device('cuda', torch.cuda.current_device())
        elif torch.cuda.is_available():
            device = torch.device('cuda:0')
        else:
            device = torch.device('cpu')

        if training:
            self.lr_scheduler = lr_scheduler
        elif device:
            if getattr(self.model, 'is_quantized', None):
                device = None
        elif (CUDA_VISIBLE_DEVICES := os.environ.get('CUDA_VISIBLE_DEVICES')) and ',' in CUDA_VISIBLE_DEVICES:
            # pip install tensor-parallel==1.0.22
            from tensor_parallel import TensorParallelPreTrainedModel
            self.model = TensorParallelPreTrainedModel(self.model, ['cuda:%d' % id for id in range(len(CUDA_VISIBLE_DEVICES.split(',')))])
            return

        if device:
            if self.model.device != device:
                self.model.to(device)
            if training and self.is_distributed:
                self.model = parallel.DistributedDataParallel(
                    self.model,
                    device_ids=[torch.cuda.current_device()]
                )

        if training and args.gradient_checkpointing:
            self.gradient_checkpointing_enable()

        if training:
            self.clear_micro_steps()
            args.patience = kwargs.pop('patience', self.patience)
        if batch_size_exponent := kwargs.pop('batch_size_exponent', 0):
            DataInstance.batch_size_exponent = batch_size_exponent

        if seq_length_exponent := kwargs.pop('seq_length_exponent', 0):
            DataInstance.seq_length_exponent = seq_length_exponent

        args.print_class_name = kwargs.pop('print_class_name', self.print_class_name)
        args.cpfs = kwargs.pop('cpfs', self.cpfs)
        args.reload = kwargs.pop('reload', None) if self.cache_path is not None else None
        args.chunk_size = kwargs.pop('chunk_size', self.chunk_size)
        args.println = kwargs.pop('println', False)

    @computed
    def deepspeed(self):
        args, kwargs = self.args, self.kwargs
        zero_stage = kwargs.pop('zero_stage', None)
        if zero_stage is not None:
            args.zero_stage = zero_stage
        return zero_stage is not None

    @computed
    def synced_gpus(self):
        if self.data_parallel_group or self.deepspeed and self.args.zero_stage == 3:
            return Object(data_parallel_group=self.data_parallel_group)

    @computed
    def device(self):
        return self.model.device

    @property
    def cache_path(self):
        return self.model_path + ('train' if self.training else 'eval') + '/'

    @computed
    def data_parallel_rank(self):
        return self.args.rank

    @computed
    def data_parallel_size(self):
        return self.world_size

    @computed
    def data_parallel_group(self):
        ...

    @computed
    def expert_model_parallel_size(self):
        return 0

    @computed
    def tensor_model_parallel_rank(self):
        ...

    def jsonl_files(self, jsonl):
        if isinstance(jsonl, str):
            jsonl = self.abspath(jsonl)
            jsonl = jsonl if os.path.isfile(jsonl) else std.listdir(jsonl)
        return jsonl

    def readlines(self, jsonl, **kwargs):
        jsonl = self.jsonl_files(jsonl)
        if isinstance(jsonl, str):
            data = (
                json.loads(line) 
                for line in Text(jsonl)
            )
        else:
            data = (
                json.loads(line) 
                for line in std.array_merge(*(
                    Text(self.abspath(file)) 
                    for file in jsonl
                ))
            )
        limit = kwargs.pop('limit', 0)
        if kwargs:
            print(self.at_rank(f"filter data with keyword arguments: {kwargs}"))
            for key, value in kwargs.items():
                data = (obj for obj in data if key not in obj or obj[key] == value)
        if limit:
            data = std.yield_from_slices(data, slice(0, limit))
        return data

    def load_data(self, **kwargs):
        # self.readline must be inherited
        extra_kwargs = {
            'enable_thinking': kwargs.pop('enable_thinking', None),
            'dictionary': kwargs.pop('dictionary', None),
        }
        def readline(data):
            yield from self.readline(data, **extra_kwargs)
        readline.dataset = self.readlines(**kwargs)
        return readline

    def load_data_cached(self, cache_path, sort=True):
        args, kwargs = self.args, self.kwargs
        if not sort:
            kwargs = {**kwargs}
            kwargs['sort'] = False
        return DataLoader(
            self.load_data(**kwargs),
            batch_size=args.batch_size,
            padding=self.padding,
            cache_path=cache_path,
            reload=args.reload,
            chunk_size=args.chunk_size,
            sort=sort,
            **self.load_data_kwargs
        )

    @computed
    def load_data_kwargs(self):
        args = self.args
        return {
            "local_rank": args.rank if args.cpfs else args.local_rank,
            "data_parallel_rank": self.data_parallel_rank,
            "data_parallel_group": self.data_parallel_group,
            "data_parallel_size": self.data_parallel_size,
            "model_max_length": self.tokenizer.model_max_length
        }

    @std.Timer('train')
    def train(self, *args):
        self.setup()
        args, kwargs = self.args, self.kwargs
        dataset = self.load_data_cached(self.cache_path, sort=kwargs.pop('sort', True))
        self.lr_scheduler.num_training_steps = args.epochs * len(dataset) // args.num_microbatches
        self.fit_generator(dataset)
        self.print_history()
        self.on_train_end()

    def on_train_end(self):
        sys.exit()

    def on_batch_end(self, steps, **metrics):
        if save_model_steps := self.args.save_model_steps:
            if not steps % save_model_steps:
                return self.save_weights(steps=steps, **metrics)

    def fit_generator(self, dataset):
        shuffle = not dataset.is_shuffled  # if dataset has already been shuffled, don't shuffle again
        history = []
        self.history = history
        args = self.args
        epochs = args.epochs
        steps = 0
        for epoch in range(epochs):
            epoch += 1
            if not args.rank:
                print(f"Epoch {epoch}/{epochs}\n")

            if shuffle:
                dataset.shuffle()

            assert self.training
            eval_metrics = self.epoch_loop(dataset, steps)
            steps = eval_metrics['steps']
            if not args.save_model_steps:
                del eval_metrics['steps']
                history.append(eval_metrics)
                eval_metrics['epoch'] = epoch
            if self.on_epoch_end(**eval_metrics):
                break

    @std.Timer('eval')
    def eval(self, *args):
        kwargs = self.kwargs
        shuffle = kwargs.pop('shuffle', False)
        dataset = self.load_data_cached(self.cache_path, sort=kwargs.pop('sort', True))
        if shuffle:
            dataset.shuffle()

        assert not self.training
        with torch.no_grad():
            status = self.epoch_loop(dataset)

        status = self.synchronize_states(status)
        if self.is_checkpointing_rank:
            print(status)
        return status

    def predict(self, inputs, **kwargs):
        assert not self.training
        return self.epoch_predict(
            DataLoader(
                inputs,
                batch_size=kwargs.pop('batch_size', None) or len(inputs),
                padding=self.padding, **kwargs))

    def is_superior(self, status):
        # patience is nan means not saving the model at any checkpoint, for debugging purposes
        if math.isnan(self.args.patience):
            return False
        # patience = 0 means saving the model at every checkpoint
        if not self.args.patience:
            return True

        if hasattr(self, 'status') and self.criteria(self.status) > self.criteria(status):
            status = ', '.join(format_dict(status))
            if not self.data_parallel_rank:
                print(f"current model with {status} is inferior to an existing model with {', '.join(format_dict(self.status))}\n")
            return False
        return True

    def criteria(self, status):
        criteria_key = self.criteria_key
        criteria = status[criteria_key]
        if criteria_key in self.loss_key:
            return -criteria
        return criteria

    def at_rank(self, message):
        if (rank := self.args.rank) is not None:
            message += f' at rank {rank}'
        return message

    @computed
    def save_file(self):
        model_file = self.model_file
        if isinstance(model_file, tuple):
            model_file = model_file[0]
        if model_file.endswith('.safetensors'):
            from safetensors.torch import save_file as safe_save_file
            def save_file(state_dict, model_file):
                safe_save_file(state_dict, model_file, metadata={"format": "pt"})
        else:
            def save_file(state_dict, model_file):
                torch.save(state_dict, model_file)
        return save_file

    def save_weights(self, **status):
        args = self.args
        if args.save_model_steps and (steps := status.get('steps')):
            self.history.append(status)
        self.history[-1] = self.synchronize_states(status)
        if self.is_checkpointing_rank or self.synced_gpus:
            # used to save huggingface format, so we can use it for hf.from_pretrained
            is_superior = self.is_superior(status) if self.is_pipeline_last_stage and not self.tensor_model_parallel_rank else False
            if is_superior:
                state_dict = self.model.state_dict()

                if self.is_pipeline_last_stage and not self.tensor_model_parallel_rank:
                    if not self.data_parallel_rank:
                        model_file = self.model_file
                        print(self.at_rank(f"saving model to {self.model_path} with {', '.join(format_dict(status))}") + '\n')
                        save_file = self.save_file
                        if isinstance(model_file, str):
                            if self.model._checkpoint_conversion_mapping:
                                state_dict = {self.model._checkpoint_key(key) : value for key, value in state_dict.items()}
                            save_file(to_device(state_dict, 'cpu'), model_file)
                        else:
                            state_dicts = [{} for _ in range(len(model_file))]
                            weight_map = self.index_json['weight_map']
                            basename = [os.path.basename(file) for file in model_file]
                            for key, value in state_dict.items():
                                checkpoint_key = self.model._checkpoint_key(key)
                                if checkpoint_key in weight_map:
                                    state_dicts[basename.index(weight_map[checkpoint_key])][checkpoint_key] = value
                            for state_dict, model_file in zip(state_dicts, model_file):
                                save_file(to_device(state_dict, 'cpu'), model_file)

                    self.status = status
                    self.__dict__['patience'] = 0
                    return
            if self.is_checkpointing_rank and 'patience' in self.__dict__:
                self.__dict__['patience'] += 1
                if self.__dict__['patience'] >= self.args.patience:
                    print(f"early stopping due to no improvement since the last {self.__dict__['patience']} checkpoints.")
                    return True  # early stopping signal

    @computed
    def is_checkpointing_rank(self):
        if self.is_distributed:
            return torch.distributed.get_rank() == 0
        return True

    def synchronize_states(self, status):
        if (data_parallel_size := self.data_parallel_size) > 1 and self.is_pipeline_last_stage and not self.tensor_model_parallel_rank:
            for key in sorted(status.keys()):
                value = status[key]
                if isinstance(value, float):
                    status[key] = self.all_reduce(
                        torch.tensor(value, device='cuda'),
                        group=self.data_parallel_group).item() / data_parallel_size

        return status

    @computed
    def on_epoch_end(self):
        return self.save_weights

    @computed
    def grouped_parameters(self):
        model = self.model
        args = self.args
        weight_decay = args.weight_decay
        lr = args.lr
        # Split weights in two groups, one with weight decay and the other not.
        if args.lora_rank:
            params_decay = []
            params_lora = []
            params_nondecay = []
            for n, p in model.named_parameters():
                if p.requires_grad:
                    if 'lora_right_weight' in n or 'lora_left_weight' in n:
                        params_lora.append(p)
                    elif len(p.shape) > 1:
                        params_decay.append(p)
                    else:
                        params_nondecay.append(p)

            return [
                {
                    "params": params_decay,
                    "weight_decay": weight_decay,
                    "lr": lr
                },
                {
                    "params": params_lora,
                    "weight_decay": weight_decay,
                    "lr": lr
                },
                {
                    "params": params_nondecay,
                    "weight_decay": 0.0,
                    "lr": lr
                },
            ]

        else:
            parameters = [p for p in model.parameters() if p.requires_grad]
            decay, nondecay = std.array_split(parameters, lambda p : len(p.shape) > 1)
            return [
                {
                    "params": decay,
                    "weight_decay": weight_decay,
                    "lr": lr
                },
                {
                    "params": nondecay,
                    "weight_decay": 0.0,
                    "lr": lr
                }
            ]

    @property
    def print_class_name(self):
        return isinstance(self.loss, tuple)

    def epoch_loop(self, dataloader, steps=0):
        total_time = 0

        loss_dict = defaultdict(float)
        loss_count_dict = defaultdict(int)

        accuracy_dict = defaultdict(float)
        accuracy_count_dict = defaultdict(int)

        num_batches = len(dataloader)
        args = self.args
        history = {
            'steps': steps
        }
        time_start = time.time()
        for steps, batch in enumerate(dataloader):
            batch = self.to_device(batch)
            try:
                batch_loss, batch_accuracy, optimizer_state = self.batch_step(*batch)
            except Exception as e:
                print(e)
                traceback.print_exc()
                inputs = batch[0]
                if isinstance(inputs, tuple):
                    inputs = inputs[0]
                print(f'inputs.shape = {inputs.shape}')
                continue

            if self.is_pipeline_last_stage and not self.tensor_model_parallel_rank:
                boolean_keys = set()
                for name, val in batch_accuracy.items():
                    accuracy_count_dict[name] += val.numel()
                    if val.dtype == torch.bool:
                        boolean_keys.add(name)
                    accuracy_dict[name] += val.sum().item()

                for name, val in batch_loss.items():
                    val_sum = val.sum()
                    if val_sum.isnan() or val_sum.isinf():
                        print(self.at_rank(f"\n{name} = {val}, is nan/inf"))
                        continue
                    val_sum = val_sum.item()
                    loss_dict[name] += val_sum
                    loss_count_dict[name] += val.numel()

                historyLoss = {name: value / loss_count_dict[name] for name, value in loss_dict.items()}
                historyAccuracy = {name: value / accuracy_count_dict[name] for name, value in accuracy_dict.items()}
                history |= historyLoss | historyAccuracy

            if self.is_checkpointing_rank:
                batch_state = OrderedDict()
                if isinstance(args.batch_size, float):
                    inputs = batch[0]
                    if isinstance(inputs, tuple):
                        inputs = inputs[0]
                    batch_state['batch_size'], *_, batch_state['seq_length'] = inputs.shape
                batch_state |= optimizer_state

                time_stop = time.time()
                total_time += time_stop - time_start
                time_start = time_stop
                # move the cursor to the previous line
                prefix = Cursor.UP_AND_RETURN if not args.println and steps else ''
                steps += 1
                progress = '%%%dd/%d' % (int(floor(log10(num_batches))) + 1, num_batches) % steps
                percentage = '%4.1f%%' % (steps / num_batches * 100)
                strs = [
                    f"{prefix}{progress} {percentage}",
                    f'ETA: {format_time(int((num_batches - steps) * total_time / steps))}',
                    *format_dict(historyLoss, (Fore.YELLOW, Style.RESET_ALL)),
                    *format_dict(historyAccuracy, (Style.BRIGHT + Fore.GREEN, Style.RESET_ALL), boolean_keys),
                    *format_dict(batch_state, (Fore.MAGENTA, Style.RESET_ALL))
                ]

                print(' - '.join(strs), '  ')

            history['steps'] += 1
            if self.on_batch_end(**history):
                break

        return history

    def to_device(self, batch):
        device = self.device
        if isinstance(device, torch.device):
            batch = tuple(
                tuple(
                    data.to(device)
                    for data in data
                ) if isinstance(data, tuple) else \
                    data.to(device)
                for data in batch
            ) if isinstance(batch, tuple) else \
                batch.to(device)
        return batch

    def to_device_pipelined(self, batch):
        device = self.device
        def to_device(i, batch):
            new_batch = batch.to(device)
            if not i:
                new_batch.next = batch.next
            return new_batch

        if isinstance(device, torch.device):
            batch = tuple(
                (
                    tuple(
                        data.to(device)
                        for data in data
                    ) if i else \
                        tuple(
                            to_device(*args)
                            for args in enumerate(data)
                        )
                ) if isinstance(data, tuple) else \
                    to_device(i, data) 
                for i, data in enumerate(batch)
            ) if isinstance(batch, tuple) else \
                to_device(0, batch)
        return batch

    @torch.no_grad()
    def epoch_predict(self, dataloader):
        if len(dataloader) > 1:
            dataloader = tqdm(dataloader)
        return torch.vstack([self.batch_step(*self.to_device(batch)) for batch in dataloader])

    def backward(self, loss):
        self.micro_steps += 1
        args = self.args
        loss = loss / args.num_microbatches
        loss.backward()
        return loss

    def clear_micro_steps(self):
        self.micro_steps = 0

    def is_gradient_accumulation_boundary(self):
        return self.micro_steps == self.args.num_microbatches

    def step(self, loss):
        optimizer_state = {}
        if self.is_gradient_accumulation_boundary():
            if error := loss.isnan() or loss.isinf():
                print(self.at_rank('skip gradient update step since nan/inf error is encountered') + '\n')
            if self.data_parallel_size > 1:
                error = self.all_reduce(error, group=self.data_parallel_group)

            optimizer = self.optimizer
            if not error:
                optimizer.step()
                self.lr_scheduler.step() # Update learning rate schedule
            optimizer_state['lr'] = self.get_lr()
            optimizer.zero_grad()
            self.clear_micro_steps()
        return optimizer_state

    def get_lr(self):
        lr = self.lr_scheduler.get_lr()
        if isinstance(lr, list):
            lr = sum(lr) / len(lr)
        return lr

    def batch_step(self, inputs, *labels):
        try:
            logits = self.forward(*inputs) if isinstance(inputs, tuple) else self.forward(inputs)
        except Exception as e:
            traceback.print_exc()
            if "out of memory" in str(e):
                if self.is_pipelined:
                    print("the training couldn't resume due to pipeline parallelism")
                    exit()
                self.empty_cache()
            raise e

        if not labels:
            return logits
        loss_dict = self.metric_dict(self.loss_key, self.loss, logits, labels)
        if self.training and self.optimizer is not None:
            state_dict = self.step(
                self.backward(
                    sum(
                        value.mean()
                        for value in loss_dict.values()
                    )
                )
            )
        else:
            state_dict = {}
        accuracy_dict = self.metric_dict(self.accuracy_key, self.accuracy, logits, labels)
        return loss_dict, accuracy_dict, state_dict

    def metric_dict(self, metric_key, metric, logits, labels):
        if isinstance(metric, tuple):
            if len(labels) < len(metric):
                labels += labels[-1:] * (len(metric) - len(labels))
            if not isinstance(logits, (tuple, list)):
                logits = (logits,) * len(metric)
            return {
                key: fn(logits, labels)
                for key, fn, logits, labels in zip(metric_key, metric, logits, labels) if key
            }
        else:
            if isinstance(labels, tuple):
                labels = labels[0]
            return {
                metric_key: metric(logits, labels)
            }

    @computed
    def loss_key(self):
        if isinstance(self.loss, tuple):
            return tuple(self.method_name(func) for func in self.loss)
        else:
            return self.method_name(self.loss)

    @computed
    def accuracy_key(self):
        if isinstance(self.accuracy, tuple):
            return tuple(self.method_name(func) for func in self.accuracy)
        else:
            return self.method_name(self.accuracy)

    def method_name(self, func):
        if inspect.ismethod(func):
            if self.args.print_class_name:
                return '%s.%s' % (func.__self__.__class__.__name__, func.__func__.__name__)
            return func.__func__.__name__
        # if inspect.isfunction(func):
        return func.__qualname__

    def set_random_seed(self):
        # If passed along, set the training seed now.
        args, kwargs = self.args, self.kwargs
        args.seed = kwargs.pop('seed', 1234)
        seed = self.args.seed
        assert seed is not None
        if kwargs.pop('full_determinism', None):
            enable_full_determinism(seed)
        else:
            set_seed(seed)

    @computed
    def weights_index_file(self):
        return weights_index_file(self.model_path)

    @computed
    def index_json(self):
        if weights_index_file := self.weights_index_file:
            with open(weights_index_file) as fp:
                return json.load(fp)

    @computed
    def model_file(self):
        if index_json := self.index_json:
            return tuple(self.model_path + name for name in sorted({*index_json['weight_map'].values()}))
        return self.model_path + WEIGHTS_NAME

    def init_config(self, config):
        kwargs = self.kwargs
        apply_chat_template = kwargs.pop('apply_chat_template', True)
        torch_dtype = kwargs.pop('torch_dtype', None)
        model_config = AutoConfig.from_pretrained(
            self.model_path,
            attn_implementation='flash_attention_2' if is_flash_attn_2_available() and int(os.getenv('NVTE_FLASH_ATTN', 1)) and torch_dtype != 'auto' else 'eager',
            do_sample=kwargs.pop('do_sample', False) or 'num_return_sequences' in kwargs or getattr(self, 'num_return_sequences', 0) > 1,
            **kwargs
        )

        tokenizer = AutoTokenizer.from_pretrained(self.model_path)
        if tokenizer_kwargs := kwargs.pop('tokenizer_kwargs', None):
            tokenizer.tokenizer_kwargs = tokenizer_kwargs
        if not apply_chat_template:
            tokenizer.apply_chat_template = None
        if model_max_length := kwargs.pop('model_max_length', None):
            tokenizer.model_max_length = model_max_length
        elif tokenizer.model_max_length == VERY_LARGE_INTEGER:
            tokenizer.model_max_length = model_config.max_position_embeddings
        self.tokenizer = tokenizer.set_pad_token(not self.args.rank, vocab_size=model_config.vocab_size)
        for key, value in config.items():
            setattr(model_config, key, value)
        config = dict(config=model_config)
        if ignore_mismatched_sizes := kwargs.pop('ignore_mismatched_sizes', None):
            config['ignore_mismatched_sizes'] = ignore_mismatched_sizes
        if torch_dtype := torch_dtype or model_config.torch_dtype:
            config['torch_dtype'] = torch_dtype
        if device_map := kwargs.pop('device_map', None):
            if (CUDA_VISIBLE_DEVICES := os.environ.get('CUDA_VISIBLE_DEVICES')) and len(CUDA_VISIBLE_DEVICES.split(',')) > 1:
                config['device_map'] = device_map
            else:
                warnings.warn(
                    f'CUDA_VISIBLE_DEVICES = {CUDA_VISIBLE_DEVICES} must contain at least 2 cuda devices when device_map is set',
                    UserWarning
                )
        return config

    @computed
    def is_pipelined(self):
        return False

    @computed
    def is_pipeline_last_stage(self):
        return True


class AutoModel(PatchModel):

    def __init__(self, pretrained_model, model_path=None, *args, **kwargs):
        super().__init__(pretrained_model, model_path)
        self.initialize(*args, **kwargs)

    def initialize(self, training=None, cls=None, config={}, **kwargs):
        """
        Args:
            training (bool, optional):
                if training = 1, the model is newly trained from the pretrained model every time it is being trained.
                if training = 0, the model is continuously trained from the previous model every time it is being trained.
                if training is None, the model is not meant for training at all.
        """
        args = Namespace()
        self.args, self.kwargs = args, kwargs
        self.init_distributed()
        model_exists = all(os.path.exists(file) for file in self.model_file) if weights_index_file(self.model_path) else weights_file(self.model_path)
        if self.model_path != self.pretrained_model and not model_exists:
            with self.barrier:
                mkdir(self.model_path)
                for file in std.listdir(self.pretrained_model, None):
                    # huggingface model files are ignored:
                    if os.path.isfile(file) and not is_hf_model(basename := os.path.basename(file)):
                        _file = self.model_path + basename
                        if not os.path.exists(_file) and not args.rank:
                            shutil.copy(file, _file)
        config = self.init_config(config)
        if not model_exists and training == 0:
            training = 1
        is_training = training is not None
        if self.set_model_parallel_world_size():
            args.use_legacy_models = kwargs.pop('use_legacy_models', None)
            config['args'] = args
            config['training'] = is_training
            config['kwargs'] = kwargs if is_training else {}

        model_path = self.pretrained_model if training else self.model_path
        with std.Timer(self.at_rank(f'loading from_pretrained {model_path}')):
            # in huggingface, loading a bfloat16 model is far faster than a float16 model.
            self.model = cls.from_pretrained(model_path, **config)

        self.training = is_training
        if training:
            self.save_config()

        if not is_training:
            self.setup()

    def set_model_parallel_world_size(self):
        kwargs = self.kwargs
        if tp := kwargs.pop('tp', 0):
            pp = kwargs.pop('pp', 1)
            ep = kwargs.pop('ep', 1)
            cp = kwargs.pop('cp', 1)
        elif pp := kwargs.pop('pp', 0):
            tp = 1
            ep = kwargs.pop('ep', 1)
            cp = kwargs.pop('cp', 1)
        elif ep := kwargs.pop('ep', 0):
            tp = pp = 1
            cp = kwargs.pop('cp', 1)
        elif cp := kwargs.pop('cp', 0):
            tp = pp = ep = 1
        else:
            tp = pp = ep = cp = 0
        args = self.args
        args.tensor_model_parallel_size = tp
        args.pipeline_model_parallel_size = pp
        args.expert_model_parallel_size = ep
        args.context_parallel_size = cp
        args.gpu_memory_utilization = self.kwargs.pop('gpu_memory_utilization', None)
        if self.deepspeed:
            args.tensor_model_parallel_size = 0
            return
        return tp

    @property
    def lang(self):
        for token in self.model_path.split('/'):
            if token in ('en', 'cn', 'jp', 'kr', 'fr', 'de'):
                return token

    def forward(self, input_ids, attention_mask=None, **kwargs):
        if attention_mask is None:
            attention_mask = self.mask(input_ids)
        return self.model(input_ids, attention_mask=attention_mask, **kwargs).logits

    @property
    def class_pipelined(self):
        return type(self)

    @computed
    def is_generative(self):
        # In Transformers, end of sentence tokens (eos_token_id) are more typically used by generative models, like GPT-2/3, which generate text and therefore need to know when to stop generating.
        # BERT, on the other hand, doesn't generate text but processes it, so it doesn't generally use an eos_token_id. Its architecture is designed for understanding the context of individual words in a provided sentence, so the concept of a sentence ending doesn't directly apply.
        return self.tokenizer.eos_token_id is not None
        # pitfalls: in LLama2-70B, model.config.eos_token_id is None, but tokenizer.eos_token_id = 2
        # return self.model.config.eos_token_id is not None

    def save_config(self, use_cache=False):
        config = self.model.config
        config.use_cache = use_cache
        if self.model_path != self.pretrained_model and not self.args.rank:
            with open(self.model_path + CONFIG_NAME, 'w') as fp:
                json.dump(config.to_diff_dict(), fp, indent=2, sort_keys=True)
            return True

    def save_weights_index_file(self):
        with open(self.weights_index_file, 'w') as fp:
            json.dump(self.index_json, fp, indent=2, sort_keys=True)

    def mask(self, *args):
        pad_token_id = self.tokenizer.pad_token_id
        mask = [(arg != pad_token_id).int() for arg in args]
        if len(mask) == 1:
            mask, = mask
        return mask

    def modules(self):
        return self.model.modules()

    def vstack_forward_with_microbatches(self, args, func):
        num_microbatches = self.args.num_microbatches
        batch_size = min(self.args.batch_size, (args[0].shape[0] + num_microbatches - 1) // num_microbatches)
        logits = [func(*args) for args in zip(*(std.batches(args, batch_size) for args in args))]
        return [torch.vstack(logits) for logits in zip(*logits)] if isinstance(logits[0], tuple) else torch.vstack(logits)

    # function decorator that modifies the behavior of a function to cater for pipeline parallelism
    def forward_with_microbatches(self, func, device='cpu'):
        @torch.no_grad()
        def forward(*args):
            return self.vstack_forward_with_microbatches(args, lambda *args : to_device(func(*args), device))
        return forward

    def abspath(self, relpath):
        if relpath is None:
            return ''
        if relpath.startswith('/'):
            return relpath

        pretrained_model = self.pretrained_model
        while True:
            abspath = os.path.join(pretrained_model, relpath)
            if os.path.exists(abspath):
                break
            if (_pretrained_model := os.path.dirname(pretrained_model)) != pretrained_model:
                pretrained_model = _pretrained_model
            else:
                break

        if os.path.isdir(abspath) and not abspath.endswith('/'):
            abspath += '/'
        return abspath

    @property
    def void_accuracy(self):
        def accuracy(*_):
            return 0
        accuracy.__qualname__ = ''
        return accuracy

    def get_padding_left(self, input_ids):
        if not len(input_ids):  # prevent infinite loop
            return 0
        pad_token_id = self.tokenizer.pad_token_id
        try:
            i = 0
            while True:
                if any(input[i] != pad_token_id for input in input_ids):
                    return i
                i += 1
        except IndexError:
            raise Exception(f'input with the minimum length consists of all pad_token_id = {pad_token_id}!')

    def get_seq_length(self, input):
        pad_token_id = self.tokenizer.pad_token_id
        for i, id in enumerate(reversed(input)):
            if id != pad_token_id:
                break

        return len(input) - i

    def padded_zeros(self, torch, is_floating_point):
        if pad_token_id := self.tokenizer.pad_token_id:
            def zeros(shape, dtype, **kwargs):
                if is_floating_point(dtype):
                    return torch.zeros(shape, dtype=dtype, **kwargs)
                return pad_token_id * torch.ones(shape, dtype=dtype, **kwargs)
        else:
            zeros = torch.zeros
        return zeros

    @computed
    def torch_zeros(self):
        return self.padded_zeros(torch, lambda dtype: dtype.is_floating_point)

    @computed
    def numpy_zeros(self):
        return self.padded_zeros(numpy, lambda dtype: numpy.issubdtype(dtype, numpy.floating))


class SequenceClassification(AutoModel):

    class_weight = None
    label_smoothing = 0.0

    def __init__(self, *args, training=None, config={}, **kwargs):
        PatchModel.__init__(self, *args)
        if kwargs.pop('class_weight', None):
            self.class_weight = [0] * len(self.id2label)

        if label_smoothing := kwargs.pop('label_smoothing', None):
            self.label_smoothing = label_smoothing

        if not config:
            id2label = self.id2label
            if isinstance(id2label, (list, tuple)):
                id2label = {id: label for id, label in enumerate(id2label)}
            config = dict(id2label=id2label)

        super().initialize(training, config=config, cls=AutoModelForSequenceClassification, **kwargs)

        # if self.is_pipeline_last_stage and hasattr(self.model.config, 'gating'):
        if self.is_pipeline_last_stage and not isinstance(self.model.score, Linear):
            self.model.score.tokenizer = self.tokenizer

    def __call__(self, text, text_pair=None, **kwargs):
        if isinstance(text, str):
            text = [text]
            is_single = True
            if text_pair is not None:
                text_pair = [text_pair]
        elif isinstance(text, (tuple, list)):
            is_single = False
        else:
            raise

        batch_size = kwargs.pop('batch_size', None)
        if text_pair is None:
            text_pair = [None] * len(text)
        inputs = [inst for text, text_pair in zip(text, text_pair) \
                  for inst in DataInstance.SequenceClassification(text=text, text_pair=text_pair)\
                    (self.tokenizer, **kwargs)]
        if batch_size is None:
            batch_size = len(inputs)
        score = self.predict(inputs, batch_size=batch_size, sort=False)

        if len(self.id2label) > 1:
            label = [self.id2label[index.item()] for index in score.argmax(-1)]
            if is_single and len(label) == 1:
                label, = label
            return label

        return score[:, 0]

    @computed
    def id2label(self):
        return AutoConfig.from_pretrained(
            self.model_path if os.path.exists(self.model_path + CONFIG_NAME) else self.pretrained_model
        ).id2label

    @computed
    def label2id(self):
        if isinstance(self.id2label, dict):
            return {label: int(index) for index, label in self.id2label.items()}
        return {label: id for id, label in enumerate(self.id2label)}

    @computed
    def label_field(self):
        return self.table_info[0]

    def readline(self, kwargs):
        label = self.label2id[kwargs[self.label_field]]
        kwargs['label'] = label
        yield from DataInstance.SequenceClassification(**kwargs)(self.tokenizer)
        if self.class_weight:
            self.class_weight[label] += 1
        # self.summarize_class_weight()

    def summarize_class_weight(self):
        if class_weight := self.class_weight:
            class_weight = [val + 1 for val in class_weight]
            class_weight = sum(class_weight) / numpy.array(class_weight)
            class_weight = class_weight / sum(class_weight) * len(class_weight)
            class_weight = class_weight ** 0.8
            print('class_weight:')
            width = max(len(label) for label in self.id2label)
            format = f'%{width}s'
            for label, weight in zip(self.id2label, class_weight):
                print(format % label, '=', weight)

            if class_weight.dtype != numpy.float32:
                class_weight = class_weight.astype(numpy.float32)

            cache_path = self.cache_path
            mkdir(cache_path)
            with open(cache_path + 'class_weight.float32', mode='wb') as file:
                file.write(class_weight.tobytes())

            self.class_weight = torch.from_numpy(class_weight)

    def loss(self, logits, labels):
        if (weight := self.class_weight) is not None:
            if isinstance(weight, list):
                weight = create_memmap(self.cache_path + 'class_weight.float32')
                weight = self.class_weight = torch.from_numpy(weight)

            weight = weight.to(labels.device)
            if weight.dtype != logits.dtype:
                weight = weight.to(logits.dtype)
        return functional.cross_entropy(
            logits, labels.long(),
            weight=weight,
            reduction='none',
            label_smoothing=self.label_smoothing)

    def accuracy(self, logits, labels):
        return logits.argmax(dim=-1) == labels

    @property
    def padding_input(self):
        return self.padding_func(self.tokenizer.pad_token_id, -1 if self.is_generative else 1)

    def save_config(self):
        if super().save_config() and (index_json := self.index_json):
            weight_map = index_json['weight_map']
            hit = False
            if 'lm_head.weight' in weight_map:
                del weight_map['lm_head.weight']
                hit = True

            if gating := getattr(self.model.config, 'gating', None):
                if 'score.reward_transform_matrix.weight' not in weight_map:
                    model_file = os.path.basename(self.model_file[-1])
                    bias = gating['bias']
                    for i in range(gating['num_layers']):
                        weight_map[f'score.gating.layers.{i}.weight'] = model_file
                        if bias & 1:
                            weight_map[f'score.gating.layers.{i}.bias'] = model_file
                        bias >>= 1
                    weight_map['score.reward_transform_matrix.weight'] = weight_map['score.regression_layer.weight'] = model_file
                    hit = True
            elif 'score.weight' not in weight_map:
                weight_map['score.weight'] = os.path.basename(self.model_file[-1])
                hit = True

            if hit:
                self.save_weights_index_file()

    @property
    def class_pipelined(self):
        return SequenceClassification

    def justify_input_ids(self, input_ids):
        attention_mask = self.mask(input_ids)
        # input_ids consist of padding-left prompts and padding-right answers
        padding_side = 0
        if self.is_generative:
            if (attention_mask[:, -1] == 0).any():
                # gpt uses padding-left inputs
                # convert answers from padding-right to padding-left for gpt
                padding_side = -1
        else:
            if (attention_mask[:, 0] == 0).any():
                # bert uses padding-right inputs
                # convert prompts from padding-left to padding-right for bert
                padding_side = 1

        args = self.args
        tensor_model_parallel_size = args.tensor_model_parallel_size
        if tensor_model_parallel_size and not args.sequence_parallel:
            tensor_model_parallel_size = 0
        if padding_side:
            seq_length = attention_mask.shape[1]
            position_ids = torch.arange(seq_length)[None, ].to(attention_mask.device)

            if padding_side > 0: # padding-right
                position_ids = position_ids + attention_mask.argmax(-1, keepdim=True)
                position_ids -= (position_ids >= seq_length).int() * seq_length
                # http://www.lemma.cn/py/?module=Tensor.EqReducedSum.of.Eq.Eq.Eq.Eq.padding_right
            else: # padding-left
                position_ids = position_ids + (1 - seq_length) + (position_ids * attention_mask).argmax(-1, keepdim=True)
                position_ids += (position_ids < 0).int() * seq_length
                # http://www.lemma.cn/py/?module=Tensor.EqReducedSum.of.Eq.Eq.Eq.Eq.padding_left
            input_ids = torch.gather(input_ids, 1, position_ids) # ie, torch.vstack([input_ids[i, position_ids[i]] for i in range(len(position_ids))])
            attention_mask = self.mask(input_ids)

            if self.expert_model_parallel_size > 1:
                padding_side = 0
            if padding_side > 0:
                padding_right = max(self.get_seq_length(input) for input in input_ids) - seq_length
                if tensor_model_parallel_size and (rem := -padding_right % tensor_model_parallel_size):
                    padding_right += rem
                if padding_right:
                    assert (input_ids[:, padding_right:] == 0).all() and (attention_mask[:, padding_right:] == 0).all()
                    input_ids = input_ids[:, :padding_right]
                    attention_mask = attention_mask[:, :padding_right]
            elif padding_side < 0:
                padding_left = self.get_padding_left(input_ids)
                if tensor_model_parallel_size and (rem := padding_left % tensor_model_parallel_size):
                    padding_left -= rem
                if padding_left:
                    assert (input_ids[:, :padding_left] == self.tokenizer.pad_token_id).all() and (attention_mask[:, :padding_left] == 0).all()
                    input_ids = input_ids[:, padding_left:]
                    attention_mask = attention_mask[:, padding_left:]
        elif tensor_model_parallel_size and (diff := -input_ids.shape[1] % tensor_model_parallel_size):
            padding = self.torch_zeros(
                (input_ids.shape[0], diff),
                dtype=input_ids.dtype,
                device=input_ids.device
            )
            input_ids = torch.hstack([padding, input_ids] if self.is_generative else [input_ids, padding])
            attention_mask = self.mask(input_ids)
        return input_ids, attention_mask

    def evaluate(self, input_ids):
        return self.forward_evaluate_func(*self.justify_input_ids(input_ids))

    @computed
    def forward_evaluate_func(self):
        if self.is_pipeline_last_stage:
            forward = self.forward
        else:
            def forward(*args):
                return self.forward(*args).transpose(0, 1)[..., 0]
        return self.forward_with_microbatches(forward)


class CausalLM(AutoModel):

    do_sample = True
    repetition_penalty = None
    temperature = None
    top_k = None
    top_p = None
    loss_type = 'token'  # sample / token / const
    prompt_key = 'prompt'

    def __init__(self, *args, cls=AutoModelForCausalLM, **kwargs):
        super().__init__(*args, cls=cls, **kwargs)
        assert self.tokenizer.eos_token_id is not None, f'eos_token is missing for {self.__class__}, please add "eos_token": "[SEP]", or "eos_token": "</s>" in {self.model_path + "tokenizer_config.json"}'
        self.loss_type = self.kwargs.pop('loss_type', self.__class__.loss_type)
        if self.loss_type == 'const':
            self.max_tokens = 1
        self.prompt_key = kwargs.pop('prompt_key', self.__class__.prompt_key)

    def init_generation_config(self, generation_config=None):
        kwargs = self.kwargs
        if generation_config:
            kwargs |= generation_config
        generation_config = self.model.generation_config
        generation_config.use_cache = True
        tokenizer = self.tokenizer
        generation_config.pad_token_id = tokenizer.pad_token_id
        generation_config.eos_token_id = tokenizer.eos_token_id
        if (do_sample := kwargs.pop('do_sample', self.do_sample)) is not None:
            generation_config.do_sample = do_sample

        if generation_config.do_sample:
            if repetition_penalty := kwargs.pop('repetition_penalty', self.repetition_penalty):
                generation_config.repetition_penalty = repetition_penalty

            if temperature := kwargs.pop('temperature', self.temperature):
                generation_config.temperature = temperature

            if top_k := kwargs.pop('top_k', self.top_k):
                generation_config.top_k = top_k

            if top_p := kwargs.pop('top_p', self.top_p):
                generation_config.top_p = top_p

            generation_config.max_new_tokens = max_new_tokens if (max_new_tokens := kwargs.pop('max_new_tokens', None)) else self.tokenizer.model_max_length

        return generation_config

    def save_config(self, use_cache=False):
        super().save_config(use_cache)
        generation_config = self.init_generation_config()
        if self.model_path != self.pretrained_model and not self.args.rank:
            with open(self.model_path + GENERATION_CONFIG_NAME, 'w') as fp:
                json.dump(generation_config.to_diff_dict(), fp, indent=2, sort_keys=True)

    def __call__(self, text, **kwargs):
        device = self.device
        if 'do_sample' not in kwargs:
            kwargs['do_sample'] = self.model.config.do_sample
        tokenizer = self.tokenizer
        if streamer := kwargs.get('streamer', None):
            streamer = streamer(tokenizer, skip_special_tokens=True)
            kwargs['streamer'] = streamer

        if tokenizer.apply_chat_template:
            text = tokenizer.apply_chat_template(
                text if isinstance(text, list) else [{'role': 'user', 'content': text}],
                tokenize=False
            )
            text += tokenizer.generation_prompt
        input_ids = tokenizer.encode(text, add_special_tokens=False, return_tensors="pt")
        assert input_ids.shape[1] < tokenizer.model_max_length
        kwargs['input_ids'] = input_ids.to(device)

        output = self.generate(**kwargs)
        output = tokenizer.batch_decode(output[:, input_ids.shape[1]:])
        output = [tokenizer.rstrip(text) for text in output]
        if len(output) == 1:
            output, = output
        return output

    # https://arxiv.org/pdf/2309.06180#page=11
    def parallel_sampling(self, input_ids, attention_mask, generation_config, **kwargs):
        model = self.model
        generate = model.generate
        kwargs['generation_config'] = generation_config
        if (num_return_sequences := generation_config.num_return_sequences) > 1:
            generation_config.num_return_sequences = 1
            batch_size, seq_length = input_ids.shape

            if is_pipeline_last_stage := self.is_pipeline_last_stage:
                output_logits = generation_config.output_logits
                model.logits = None
                if output_hidden_states := generation_config.output_hidden_states:
                    model.hidden_states = None
                generation_config.output_logits = True
                device = input_ids.device
                model._prepare_special_tokens(generation_config, True, device=device)
                # prepare distribution pre_processing samplers
                logits_processor = model._get_logits_processor(
                    generation_config=generation_config,
                    input_ids_seq_length=seq_length,
                    encoder_input_ids=input_ids,
                    prefix_allowed_tokens_fn=None,
                    logits_processor=[]
                )
            # input_ids must be cloned, or it will be modified!
            for k in range(num_return_sequences):
                self.empty_cache()
                if k:
                    assert all(past_key_value[0].shape[2] == seq_length == input_ids.shape[1] - 1 for past_key_value in kwargs['past_key_values'])
                output = generate(input_ids.clone(), attention_mask=attention_mask, **kwargs)
                if k:
                    assert not is_pipeline_last_stage or output_logits or output.logits is None
                    pop_next_tokens(input_ids)
                    pop_next_tokens(attention_mask)
                    yield output
                    if k == num_return_sequences - 1:
                        generation_config.max_new_tokens += 1
                        break
                else:
                    yield output
                    generation_config.max_new_tokens -= 1
                    if is_pipeline_last_stage:
                        next_token_logits = output.logits[0]  # this value is constant during batch generation with num-return-sequences > 1
                        # pre-process distribution
                        next_token_scores = logits_processor(input_ids, next_token_logits)
                        if output_logits:
                            model.logits = next_token_logits,
                        else:
                            generation_config.output_logits = None
                            del output.logits
                        if output_hidden_states:
                            model.hidden_states = output.hidden_states[0],
                    # prefix caching: prompt KV cache reuse
                    kwargs['past_key_values'] = DynamicCache.from_legacy_cache(tuple((self.get_past_key(past_key, seq_length), self.get_past_value(past_value, seq_length)) for past_key, past_value in output.past_key_values))

                if is_pipeline_last_stage:
                    # sample
                    next_tokens = torch.multinomial(functional.softmax(next_token_scores, dim=-1), num_samples=1)
                    assert (next_tokens != self.tokenizer.pad_token_id).all()
                    if self.is_pipelined:
                        send_from_last_pipeline_stage(next_tokens)
                else:
                    next_tokens = recv_from_last_pipeline_stage((batch_size, 1), input_ids.dtype)
                # update generated ids, model inputs, and length for next step
                push_next_tokens(input_ids, next_tokens)
                push_next_tokens(attention_mask, torch.ones_like(next_tokens))
            generation_config.num_return_sequences = num_return_sequences
        else:
            assert num_return_sequences == 1
            self.empty_cache()
            yield generate(input_ids.clone(), attention_mask=attention_mask, **kwargs)

    def generation_config(self, do_sample=True, **kwargs):
        generation_config = copy.deepcopy(self.model.generation_config)
        if generation_config.do_sample ^ do_sample:
            generation_config.do_sample = do_sample
            if do_sample:
                generation_config.repetition_penalty = kwargs.pop('repetition_penalty', 1.01) # used by RepetitionPenaltyLogitsProcessor
                # higher values of temperature, top_k, top_p indicate more diversity while lower values may lead to more predictable and repetitive answers
                generation_config.temperature = kwargs.pop('temperature', 0.7) # used by TemperatureLogitsWarper
                generation_config.top_k = kwargs.pop('top_k', 50) # used by TopKLogitsWarper
                generation_config.top_p = kwargs.pop('top_p', 0.9) # used by TopPLogitsWarper
        if generation_config.pad_token_id is None:
            generation_config.pad_token_id = self.tokenizer.pad_token_id
        return generation_config, generation_config.update(**kwargs)  # All unused kwargs must be model kwargs

    def generate(self, input_ids, attention_mask=None, **kwargs):
        assert not self.training
        generation_config, kwargs = self.generation_config(kwargs.pop('do_sample', True), **kwargs)
        seq_length = input_ids.shape[1]
        generation_config.min_new_tokens = 2  # generate at least two tokens
        # generation_config.min_length = generation_config.min_new_tokens + input_ids_length # done in GenerationMixin._prepare_generated_length
        max_new_tokens = self.tokenizer.model_max_length - seq_length
        if generation_config.max_new_tokens is None or generation_config.max_new_tokens > max_new_tokens:
            generation_config.max_new_tokens = max_new_tokens

        kwargs['synced_gpus'] = self.synced_gpus
        if attention_mask is None:
            attention_mask = self.mask(input_ids)
        assert all(attention_mask[:, -1] != 0), f"input_ids should padding-left, but got attention_mask[:, -1] = {attention_mask[:, -1]}"
        if generation_config.return_dict_in_generate == 'parallel_sampling':
            generate = self.parallel_sampling
            if streamer := kwargs.get('streamer'):
                streamer.num_return_sequences = generation_config.num_return_sequences
                streamer.name = self.__class__.__name__
            generation_config.return_dict_in_generate = True
            kwargs['use_model_defaults'] = False  # prevent modification of generation_config.num_return_sequences
        else:
            generate = self.model.generate
        return generate(
            input_ids,
            attention_mask=attention_mask,
            generation_config=generation_config,
            **kwargs
        )

    @property
    def padding_label(self):
        return self.padding_func(self.tokenizer.pad_token_id)

    def aggregate(self, loss, mask):
        match self.loss_type:
            case 'sample':
                # GRPO: sample/sequence-level loss, (loss.sum(1) / mask.sum(1)).mean()
                seq_length = mask.sum(1) 
            case 'token':
                # DAPO: [Token-Level Policy Gradient Loss](https://arxiv.org/pdf/2503.14476#page=6)
                # mathematical proof: http://www.lemma.cn/lean/?module=Tensor.DivSumSum.eq.MeanDiv_MeanSum
                seq_length = mask.sum(1).float().mean()
            case 'const':
                # Dr.GRPO: eliminate [Response-level length bias](https://arxiv.org/pdf/2503.20783#page=6) using max_tokens
                self.max_tokens = max(self.max_tokens, mask.shape[1])
                seq_length = self.max_tokens
        return loss.sum(1) / seq_length

    # perplexity = loss.exp()
    def loss(self, logits, labels):
        batch_size, *_, hidden_size = logits.shape
        return self.aggregate(
            functional.cross_entropy(
                logits.reshape(-1, hidden_size),
                labels.reshape(-1),
                reduction='none'
            ).view(batch_size, -1), 
            self.mask(labels)
        )

    # token_accuracy
    def accuracy(self, logits, labels):
        # perform greedy search algorithm for evaluation purposes:
        accuracy = logits.argmax(-1) == labels
        mask = self.mask(labels)
        # determine the token level accuracy
        return self.aggregate(accuracy * mask, mask)

    def selective_log_softmax(self, logits, answer, mask=None):
        # https://github.com/openai/lm-human-preferences/blob/cbfd210bb8b08f6bc5c26878c10984b90f516c66/lm_human_preferences/policy.py#L121
        # simulate the sampling process: when calculating the log probability of responses, the model first outputs the logits of the tokens in the responses, followed by dividing the logits with the sampling temperature
        # [TemperatureLogitsWarper](https://github.com/huggingface/transformers/blob/main/src/transformers/generation/logits_process.py#L293)
        logits /= self.model.generation_config.temperature
        if logits.shape[1] > answer.shape[1]:
            logits = logits[:, -answer.shape[1] - 1:-1]
        # effectively the same as -CausalLM.loss(logits, answer)
        log_probs = logits.log_softmax(-1).gather(-1, answer.unsqueeze(-1)).squeeze(-1)
        # not using logits.log_softmax(-1, dtype=torch.float), reasons:
        # https://github.com/huggingface/trl/blob/v0.19.0/trl/trainer/utils.py#L1778
        # https://github.com/deepspeedai/DeepSpeedExamples/blob/master/applications/DeepSpeed-Chat/dschat/rlhf/ppo_trainer.py#L38
        # https://github.com/volcengine/verl/blob/dd13051602a53a2f3c82a06d606b5073bdb521c4/verl/utils/torch_functional.py#L111
        # https://github.com/alibaba/ChatLearn/blob/00778e87347e9d0667f820e3cb758a7555e8e709/chatlearn/algorithm/grpo_utils/trainer_utils.py#L47
        # https://github.com/modelscope/ms-swift/blob/955874bf1902a7b8024cedefc2e335846ce1c5e1/swift/trainers/sequence_parallel/utils.py#L291
        return log_probs if mask is None else log_probs * mask

    def logprobs_from_logits(self, logits, answers, mask=None):
        return self.selective_log_softmax(logits, answers, mask) if self.is_pipeline_last_stage else torch.empty(answers.shape, dtype=logits.dtype, device=answers.device)

    @computed
    def forward_inference(self):
        return self.create_forward_func(self.forward)

    def create_forward_func(self, forward, **kwargs):
        return self.forward_with_microbatches(lambda *args: self.logprobs_from_logits(forward(*args[:2], **kwargs), *args[2:]))

    @property
    def gpt_model(self):
        this = self.model.module
        if self.training and self.data_parallel_group:
            this = this.module
        return this

    def init_generation(self):
        this = self.gpt_model
        this.device = self.device
        if self.is_pipelined:
            forward_generate = self.forward_with_pipeline(this.forward)
            forward_training = this.forward
            @__set__(this)
            def forward(input_ids, *args, position_ids=None, **kwargs):
                # in GenerationMixin.prepare_inputs_for_generation, make sure 'position_ids' in inspect.signature(forward).parameters.keys()
                return (forward_generate if kwargs.get('use_cache') else forward_training)(input_ids, *args, position_ids=position_ids, **kwargs)

            if not self.is_pipeline_last_stage:
                this._sample = this._sample_with_pipeline

        self.model.generate = this.generate
        return this

    def get_past_key(self, past_key, seq_length):
        return past_key[..., :seq_length, :].cpu()

    get_past_value = get_past_key

    def justify_input_ids(self, input_ids, diff, padding_side):
        # assuming that the last dimension is the sequence length
        padding = self.torch_zeros(
            (*input_ids.shape[:-1], diff),
            dtype=input_ids.dtype,
            device=input_ids.device
        )
        return torch.cat([padding, input_ids] if padding_side < 0 else [input_ids, padding], len(input_ids.shape) - 1)

    def insert_padding_left(self, tensor, padding_left):
        return torch.hstack([
            self.torch_zeros(
                (padding_left,),
                dtype=tensor.dtype,
                device=tensor.device
            ),
            tensor
        ])

    @computed
    def streamer(self):
        if self.debug and not self.tensor_model_parallel_rank and not self.data_parallel_rank and self.is_pipeline_last_stage:
            return TextIteratorStreamer(self.tokenizer, 1, 0)


from .transformers import *
