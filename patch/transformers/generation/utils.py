import torch, inspect
from torch import distributed
from transformers.cache_utils import DynamicCache
from transformers.generation.utils import GenerationMixin
from transformers.generation.logits_process import MinLengthLogitsProcessor
from patch import Inject
from ...cuda import to_device


@Inject
class GenerationMixin:
    main_input_name = "input_ids"

    def _sample(self, prompts, **kwargs,):
        output = GenerationMixin._sample.__func__(self, prompts, **kwargs)
        generation_config = kwargs['generation_config']
        if generation_config.output_logits:
            if self.logits:
                output.logits = self.logits + output.logits
            output.logits = to_device(output.logits, 'cpu')

        if generation_config.return_dict_in_generate and (output_hidden_states := generation_config.output_hidden_states):
            pad_token_id = generation_config.pad_token_id
            input_ids = output.sequences
            past_key_values = output.past_key_values
            if past_key_values is not None:
                past_length = (
                    past_key_values.get_seq_length()
                    if hasattr(past_key_values, "get_seq_length")
                    else past_key_values[0][0].shape[2]
                )
            else:
                past_length = 0
            next_sequence_length = input_ids.shape[1] - past_length
            assert next_sequence_length == 1
            # Support both APIs: transformers 5.x uses next_sequence_length
            prepare_kwargs = {
                "past_key_values": past_key_values,
                "attention_mask": (input_ids != pad_token_id).int(),
                "use_cache": True,
            }
            if "next_sequence_length" in inspect.signature(GenerationMixin.prepare_inputs_for_generation.__func__).parameters:
                prepare_kwargs["next_sequence_length"] = next_sequence_length
            else:
                prepare_kwargs["cache_position"] = torch.arange(
                    past_length, input_ids.shape[1], dtype=torch.long, device=input_ids.device
                )
            model_inputs = self.prepare_inputs_for_generation(input_ids, **prepare_kwargs)

            # forward pass to get next token
            outputs = self(
                **model_inputs,
                return_dict=True,
                output_attentions=generation_config.output_attentions,
                output_hidden_states=output_hidden_states,
            )

            if self.config.is_encoder_decoder:
                output.hidden_states = output.decoder_hidden_states
                outputs.hidden_states = outputs.decoder_hidden_states

            answer_len = input_ids.shape[1] - prompts.shape[1] + 1
            if self.hidden_states:
                output.hidden_states = self.hidden_states + output.hidden_states
                answer_len += 1

            hidden_states = output.hidden_states
            hidden_states += outputs.hidden_states,
            output.hidden_states = output.hidden_states[0][:, -1:],
            assert outputs.logits.shape[1] == 1
            output.logits += outputs.logits[:, 0, :].to('cpu'),
            hidden_states = torch.concat([output.hidden_states[0], *hidden_states[1:]], 1)

            assert hidden_states.shape[:2] == (input_ids.shape[0], answer_len)
            output.logits =  torch.stack(output.logits).transpose(0, 1)
            output.logits = self.concat(
                self.score(hidden_states).to('cpu'),
                output.logits,
                pad_token_id
            )
            output.logits = output.logits.transpose(0, 1)
        return output

    def _has_unfinished_sequences(self, this_peer_finished: bool, synced_gpus: bool, device: torch.device, cur_len=None, max_length=None) -> bool:
        """
        pass group=synced_gpus.data_parallel_group instead of None in `distributed.all_reduce`
        """
        if synced_gpus:
            # Under synced_gpus the `forward` call must continue until all gpus complete their sequence.
            # The following logic allows an early break if all peers finished generating their sequence
            this_peer_finished_flag = torch.tensor(0 if this_peer_finished else 1, dtype=torch.int).to(device)
            # send 0 if we finished, 1 otherwise
            distributed.all_reduce(this_peer_finished_flag, op=distributed.ReduceOp.SUM, group=synced_gpus.data_parallel_group)
            # did all peers finish? the reduced sum will be 0 then
            if not this_peer_finished_flag:
                return False
        elif this_peer_finished:
            return False
        return True

    def _validate_model_kwargs(self, *_):
        ...

    def _get_logits_processor(self, generation_config, *args, **kwargs):
        logits_processor = GenerationMixin._get_logits_processor.__func__(self, generation_config, *args, **kwargs)
        for processor in logits_processor:
            if isinstance(processor, MinLengthLogitsProcessor):
                processor.pad_token_id = generation_config.pad_token_id
                break
        return logits_processor

    def concat(self, scores, logits, pad_token_id=0):
        return torch.concat(
            [
                logits[..., :pad_token_id],
                scores,
                logits[..., pad_token_id + 1:]
            ],
            -1
        )

    def prepare_inputs_for_generation(self, input_ids, past_key_values=None, **kwargs):
        if past_key_values:
            past_key_value_0 = past_key_values[0][0]
            if past_key_value_0 is not None and past_key_value_0.device != (device := input_ids.device):
                past_key_values = DynamicCache.from_legacy_cache(tuple((past_key.to(device), past_value.to(device)) for past_key, past_value in past_key_values))
        return GenerationMixin.prepare_inputs_for_generation.__func__(self, input_ids, past_key_values, **kwargs)
