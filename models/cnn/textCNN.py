from models import *
from torch import nn
import torch
import torch.nn.functional as F
from std import computed, Object
from patch.core import SequenceClassification
from patch.data import DataInstance


class TextCNNModule(nn.Module):
    def __init__(self, config, embedding_pretrained=None):
        super(TextCNNModule, self).__init__()
        embedding_dim = config.embedding_dim
        padding_idx = config.pad_token_id
        if embedding_pretrained is None:
            self.embedding = nn.Embedding(config.vocab_size, config.embedding_dim, padding_idx=padding_idx)
        else:
            if embedding_pretrained.shape[1] > embedding_dim:
                embedding_pretrained = embedding_pretrained[:, :embedding_dim]
            self.embedding = nn.Embedding.from_pretrained(embedding_pretrained, freeze=False, padding_idx=padding_idx)

        self.convs = nn.ModuleList([nn.Conv2d(1, config.num_filters, (k, embedding_dim)) for k in config.filter_sizes]) # dilation=1
        self.dropout = nn.Dropout(config.dropout)
        self.fc = nn.Linear(config.num_filters * len(config.filter_sizes), config.num_labels)
        self.config = config
        self.device = 'cpu'

    def conv_and_pool(self, x, conv):
        x = F.relu(conv(x)).squeeze(3)
        return F.max_pool1d(x, x.size(2)).squeeze(2)

    def forward(self, input_ids, attention_mask):
        out = self.embedding(input_ids)
        out = out.unsqueeze(1)
        out = torch.cat([self.conv_and_pool(out, conv) for conv in self.convs], 1)
        out = self.dropout(out)
        return Object(logits=self.fc(out))

    def to(self, device):
        device = torch.device(device)
        super().to(device)
        self.device = device


class TextCNNClassification(SequenceClassification):

    dropout = 0.1
    num_filters = 64
    embedding_dim = 64
    filter_sizes = 2, 3, 4
    lr = 0.001

    def __init__(self, pretrained_model, task, training=None, **kwargs):
        if training is None:
            self.pretrained_model = pretrained_model
            self.task = task
            model = TextCNNModule(**self.init_config(kwargs))
            model.load_state_dict(torch.load(self.model_file))
            self.model = model
            self.training = False
        else:
            super().__init__(pretrained_model, task, training, **kwargs)
            config = self.model.config

            embedding_pretrained = self.model.get_input_embeddings()
            padding_idx = embedding_pretrained.padding_idx
            embedding_pretrained = embedding_pretrained.weight.data

            assert padding_idx == config.pad_token_id
            kwargs = self.kwargs
            config.dropout = kwargs.pop('dropout', self.dropout)
            config.num_filters = kwargs.pop('num_filters', self.num_filters)
            config.embedding_dim = kwargs.pop('embedding_dim', self.embedding_dim)
            config.filter_sizes = kwargs.pop('filter_sizes', self.filter_sizes)
            self.model = TextCNNModule(config, embedding_pretrained=embedding_pretrained)
            if training is True:
                self.save_config()

    def load_data(self, training=1, **kwargs):
        from patch import MySQL
        label_field = self.label_field
        label2id = self.label2id
        model_min_length = max(self.model.config.filter_sizes)

        from tqdm import tqdm
        with MySQL.instance as instance:
            if lang := self.lang:
                kwargs['lang'] = lang
            data = instance.select(self.task, training=training, dictionary=True, where="label regexp 'politics|unknown'", **kwargs)
            for kwargs in tqdm(data):
                label = label2id[kwargs[label_field]]
                kwargs['label'] = label
                for inst in DataInstance.SequenceClassification(**kwargs)(self.tokenizer):
                    if inst.seq_length >= model_min_length:
                        yield inst

                if self.class_weight:
                    self.class_weight[label] += 1

        self.summarize_class_weight()

    @computed
    def id2label(self):
        return ['unknown', 'politics']


instance = TextCNNClassification.instance


# bash run.sh models.cnn.textCNN.instance.train bert-base-chinese/toxity --batch-size 128 --lang cn --model-max-length 4096
# bash run.sh models.cnn.textCNN.instance.train bert-base-uncased/toxity --batch-size 128 --lang en --model-max-length 4096
# bash run.sh models.cnn.textCNN.instance.eval bert-base-chinese/toxity --batch-size 128 --lang cn --model-max-length 4096
# bash run.sh models.cnn.textCNN.instance.eval bert-base-uncased/toxity --batch-size 128 --lang en --model-max-length 4096

if __name__ == '__main__':
    # instance.train('bert-base-chinese/toxity', batch_size=128, limit=100000, order='rand()', epochs=10, reload=True, lang='cn', model_max_length=4096, eval=True)
    # instance.train('bert-base-uncased/toxity', batch_size=128, limit=100000, order='rand()', epochs=10, reload=True, lang='en', model_max_length=4096, eval=True)
    # instance.eval('bert-base-chinese/toxity', batch_size=128, lang='cn', model_max_length=4096)
    # instance.eval('bert-base-uncased/toxity', batch_size=128, lang='en', model_max_length=4096)
    print(instance('bert-base-chinese/toxity', model_max_length=4096)(text='你是谁'))
    print(instance('bert-base-uncased/toxity', model_max_length=4096)(text='who are you?'))


