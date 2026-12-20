import torch
from transformers.integrations.mxfp4 import FP4_VALUES

# Mathematical formula for Mantissa eXchange Floating Point 4-bit, n is in 0..15
def mxfp4_values(n):
    M = n & 1  # Mantissa/significand
    E = (n >> 1) & 3  # Exponent
    S = n >> 3  # Sign
    bias = bool(E) # sign(E), Exponent bias (or normalization adjustment)
    return (-1) ** S * (2 ** (E - bias)) * (M / 2 + bias)

assert [mxfp4_values(i) for i in range(16)] == FP4_VALUES

BOUNDARIES = torch.tensor([
    -5.0, -3.5, -2.5, -1.75, -1.25, -0.75, -0.25,
     0.25, 0.75, 1.25, 1.75, 2.5, 3.5, 5.0
], dtype=torch.bfloat16, device='cuda')

# https://arxiv.org/pdf/2502.20586
def quantize_moe_tensor(
    x: torch.Tensor,
) -> tuple[torch.Tensor, torch.Tensor]:
    """
    Quantizes a tensor of bfloat16 values back into packed FP4 format.

    Args:
        x: Input tensor of shape (rows_total, 2*B) with bfloat16 values.

    Returns:
        blocks: Packed tensor of uint8 values of shape (rows_total, B).
        scale: Scale factor as a uint8 tensor (shape (rows_total,)).
    """
    B2 = x.shape[0]
    assert B2 % 2 == 0, "Input tensor length must be even."
    B = B2 // 2

    # Step 1: Find the scale factor
    m = torch.max(x.abs(), dim=-1).values()
    # what if some of m is zero??
    m = torch.ceil(torch.log2(m / 6.0))
    s = torch.clamp(m, min=-127, max=128)

    # Step 2: Scale the tensor
    x_scaled = x / (2.0 ** s)

    # Step 3: Map to closest FP4 value
    indices = torch.bucketize(x_scaled, BOUNDARIES)
    # https://arxiv.org/pdf/2501.17116#page=13

    # Adjust for signed zeros
    is_zero = x_scaled == 0
    is_neg_zero = is_zero & torch.signbit(x_scaled)
    indices[is_zero] = 0  # Default to positive zero
    indices[is_neg_zero] = 8  # Override for negative zero

    # Step 4: Pack indices into uint8 blocks
    indices = indices.reshape(B, 2)
    low_nibble = indices[:, 0]
    high_nibble = indices[:, 1]
    blocks = (high_nibble << 4) | low_nibble
    blocks = blocks.to(torch.uint8)

    # Step 5: Prepare scale factor
    scale = s + 127
    return blocks, scale
