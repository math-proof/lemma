from std import computed
from models import *
from patch.core import CausalLM, DataInstance


def load_latex():
    from patch import MySQL
    while True:
        latex = []
        ids = []
        for obj in MySQL.instance.select('arxiv', limit=100, dictionary=True):
            # print(obj['text'])
            for m in re.finditer("\$\$(.+?)\$\$|\$([^$]+?)\$|\\\[([^\[\]]+?)\\\]", obj['text']):
                if m[1]:
                    latex.append(m[1])
                elif m[2]:
                    latex.append(m[2])
                elif m[3]:
                    latex.append(m[3])

                print(latex[-1])
            ids.append(obj['id'])

        if not ids:
            break

        rowcount = MySQL.instance.load_data('axiom.latex', [dict(id=0, latex=latex, python='', training=0) for latex in latex if len(latex) > 3])
        print('insert rowcount =', rowcount)

        rowcount = MySQL.instance.executemany('delete from arxiv where id = %s', [(id,) for id in ids])
        print('delete rowcount =', rowcount)


class CausalLM(CausalLM):

    @computed
    def table_info(self):
        from patch import MySQL
        textField = []
        with MySQL.instance as instance:
            for Field, Type, *_ in instance.query(f"show full columns from {self.task}"):
                if isinstance(Type, bytes):
                    Type = Type.decode()

                if Type == 'text':
                    textField.append(Field)

        return textField

    @computed
    def prompt_field(self):
        return self.table_info[0]

    @computed
    def answer_field(self):
        return self.table_info[1]

    def load_data(self, training=1, **kwargs):
        from patch import MySQL
        prompt_field = self.prompt_field
        answer_field = self.answer_field
        from tqdm import tqdm
        with MySQL.instance as instance:
            if lang := self.lang:
                kwargs['lang'] = lang
            for kwargs in tqdm(instance.select(self.task, training=training, dictionary=True, **kwargs)):
                kwargs['prompt'], kwargs['answer'] = kwargs[prompt_field], kwargs[answer_field]
                yield from DataInstance.CausalLM(**kwargs)(self.tokenizer)

instance = CausalLM.instance

# export MYSQL_DATABASE=axiom && bash run.sh models.gpt.sft.latex.instance.train facebook/opt-2.7b/latex --lora-rank 4 --zero-stage 3 --gradient-checkpointing