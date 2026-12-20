from patch import Inject
from transformers.optimization import LambdaLR


@Inject
class LambdaLR:
    @property
    def num_training_steps(self):
        return self.lr_lambdas[0].keywords['num_training_steps']

    @num_training_steps.setter
    def num_training_steps(self, num_training_steps):
        for lr_lambda in self.lr_lambdas:
            lr_lambda.keywords['num_training_steps'] = num_training_steps

