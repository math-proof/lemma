import regex as re
try:
    from transformers.models.bert.tokenization_bert import BertTokenizerFast
except ImportError as e:
    print(e)
    from transformers.models.bert.tokenization_bert_fast import BertTokenizerFast
from patch import Inject


# https://www.regular-expressions.info/unicode.html
@Inject
class BertTokenizerFast:
    def decode(self, *args, **kwargs):
        return re.sub(
            r'(?<=\p{Han}|\p{Punctuation}) (?=\p{Han}|\p{Punctuation})',
            '',
            BertTokenizerFast.__mro__[1].decode(self, *args, **kwargs)
        )
