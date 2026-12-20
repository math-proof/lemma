import torch
from ..attention import _prepare_decoder_attention_mask


def create_causal_mask(config, input_ids, attention_mask, past_key_values=None, **kwargs):
    if config._attn_implementation == 'eager':
        attention_mask = _prepare_decoder_attention_mask(
            attention_mask,
            input_ids.shape,
            past_key_values[0][0].shape[2] if past_key_values else 0,
            sliding_window=kwargs.get('sliding_window')
        )
    return attention_mask


def create_float_mask(mask, dtype):
    return torch.where(
        mask, 
        torch.tensor(
            0.0,
            device=mask.device,
            dtype=dtype
        ),
        torch.finfo(dtype).min
    )
