from models import *
from patch.core import SequenceClassification

# bash run.sh models.classifier.instance.train bert-base-chinese/toxity --batch-size 48 --deepspeed --class-weight --label-smoothing 0.1 --save-model-steps 10000 --learning-rate=0.001
# bash run.sh models.classifier.instance.train bert-base-uncased/toxity --batch-size 48 --deepspeed --class-weight --label-smoothing 0.1 --save-model-steps 10000 --learning-rate=0.001
instance = SequenceClassification.instance

if __name__ == '__main__':
    label = instance('nghuyong/ernie-3.0-base-zh/toxity//', model_max_length=512)(text='我不喜欢你！', split=True)
    print(label)
    label = instance('google/electra-base-discriminator/toxity//')(text='I dont like you', split=True)
    print(label)

    label = instance('nghuyong/ernie-3.0-base-zh/toxity//', model_max_length=512)(text='我不喜欢你！' * 512, split=True)
    print(label)
    label = instance('google/electra-base-discriminator/toxity//')(text='I dont like you' * 512, split=True)
    print(label)
    # instance.train('nghuyong/ernie-3.0-base-zh/toxity', batch_size=2, limit=10000, order='rand()', epochs=10, reload=True)

