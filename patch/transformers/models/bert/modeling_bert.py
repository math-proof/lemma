from transformers.models.bert.modeling_bert import BertForSequenceClassification
from patch import Inject


@Inject
class BertForSequenceClassification:
    @property
    def score(self):
        return self.classifier
