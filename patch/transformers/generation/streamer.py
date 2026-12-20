import random, re
from colorama import Fore, Style
from transformers.generation.streamers import TextIteratorStreamer


class TextIteratorStreamer(TextIteratorStreamer):

    foreground_color = Fore.LIGHTWHITE_EX, Fore.LIGHTCYAN_EX, Fore.LIGHTRED_EX, Fore.CYAN

    def __init__(
            self,
            tokenizer,
            num_return_sequences=1,
            index=0,
            skip_special_tokens=True,
        ):
        super().__init__(tokenizer, skip_special_tokens=skip_special_tokens)
        self.foreground_color = self.__class__.foreground_color[2]
        self.num_return_sequences = num_return_sequences
        self.index = index

    @property
    def name(self):
        return self.__dict__.get('name', self.__class__.__name__)

    @name.setter
    def name(self, name):
        if self.__dict__.get('name') != name:
            self.__dict__['name'] = name
            foreground_color = self.__class__.foreground_color
            i = foreground_color.index(self.foreground_color)
            i += -2 if i & 2 else 2
            i &= -2
            self.foreground_color = foreground_color[i]

    def put(self, value):
        batch_size, *seq_length = value.shape
        if seq_length:
            if not (index := self.index):
                print()
            self.selectedIndex = selectedIndex = random.randrange(0, batch_size)
            self.value = value
            value = value[selectedIndex:selectedIndex + 1]
            title = self.name
            if self.num_return_sequences > 1:
                title += f' {index + 1}/{self.num_return_sequences}'
            print(f"{Fore.LIGHTMAGENTA_EX}{title}: batch-size = {batch_size}")
            print(self.foreground_color, end='')
            print(self.decode_prompt(*value), end='')
        else:
            if value[selectedIndex := self.selectedIndex] == (pad_token_id := self.tokenizer.pad_token_id):
                for i in range(batch_size):
                    i = (selectedIndex + i) % batch_size
                    if value[i] != pad_token_id:
                        super().end()  # flush the previous unfinished answer
                        self.selectedIndex = selectedIndex = i
                        foreground_color = self.__class__.foreground_color
                        i = foreground_color.index(self.foreground_color)
                        i += -1 if i & 1 else 1
                        self.foreground_color = foreground_color[i]
                        print(f"\n{self.foreground_color}{self.decode_prompt(self.value[selectedIndex if selectedIndex < len(self.value) else 0])}......", end='')
                        break
                else:
                    return super().end()
                assert value[selectedIndex] != pad_token_id
            super().put(value[selectedIndex:selectedIndex + 1])

    def on_finalized_text(self, text, **kwargs):
        print(text, end='')

    def end(self):
        super().end()
        print()
        print(Style.RESET_ALL, end='')
        self.index += 1
        if self.index == self.num_return_sequences:
            self.index = 0

    def decode_prompt(self, text):
        return decode_prompt(self.tokenizer, text, **self.decode_kwargs)


def decode_prompt(tokenizer, text, skip_special_tokens=True):
    if newline_token_id := tokenizer.newline_token_id:
        special_tokens = {*tokenizer.added_tokens_encoder.values()} - {tokenizer.pad_token_id}
        text = [newline_token_id if id in special_tokens else id for id in text.tolist()]
    text = re.split('\n+', tokenizer.decode(text, skip_special_tokens).lstrip())
    if len(text) > 9:
        del text[5:-5]
        text[4] = '......'
    return '\n'.join(text)

def decode_answer(tokenizer, text, skip_special_tokens=True):
    last_token_id = text[-1]
    text = tokenizer.decode(text, skip_special_tokens)
    if last_token_id not in (tokenizer.eos_token_id, tokenizer.pad_token_id):
       text += f'{Fore.YELLOW}⋯{Style.RESET_ALL}'
    return text
