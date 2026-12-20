from torch import nn
import torch

class GLUCNN(nn.Module):

    def __init__(self, hidden_size, kernel_size, dilation):
        super().__init__()
        # https://pytorch.org/docs/master/generated/torch.nn.LayerNorm.html?highlight=layernorm#torch.nn.LayerNorm
        self.layernorm = nn.LayerNorm(hidden_size)
        padding = self.initial_offset((dilation,), (kernel_size,))

        self.conv1d = nn.Conv1d(hidden_size, hidden_size * 2, kernel_size, dilation=dilation, padding=padding)
# http://localhost/sympy/axiom.php?module=Tensor.Eq.of.Eq_Stack_Bool_In.conv1d
    def initial_offset(self, dilation, kernel_size, i=0):
        return (kernel_size[i] - 1) // 2 * dilation[i] + (dilation[i] // 2) * (1 - kernel_size[i] % 2)

    def forward(self, inputs, mask=None):
        if mask is not None:
            inputs *= torch.unsqueeze(mask, -1).float()

        outputs = self.conv1d(inputs.permute(0, 2, 1)).permute(0, 2, 1)
        filters = self.conv1d.out_channels // 2

        return self.layernorm(inputs + outputs[..., :filters] * torch.sigmoid(outputs[..., filters:]))
