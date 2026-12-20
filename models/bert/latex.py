import os, json
os.environ['MYSQL_DATABASE'] = 'axiom'

from FlagEmbedding import FlagModel
# 'BAAI/bge-base-en'
instance = FlagModel('~/gitlab/assets/models--BAAI--bge-base-en/snapshots/90e113f4f9cd0c83220c873b94ca7bc37f85de97/', use_fp16=True) # Setting use_fp16 to True speeds up computation with a slight performance degradation

from patch import MySQL

ids, embeddings = zip(*((id, json.loads(embedding)) for id, latex, mathml, offset, patent_id, embedding, training in MySQL.instance.select('PatentMathIR')))

import torch
device = 'cuda:0'
embeddings = torch.tensor(embeddings, dtype=torch.float16)
embeddings = embeddings.to('cuda:0')


class SearchItem:
    def __init__(self, id, similarity):
        self.id = id
        self.similarity = similarity

    def __lt__(self, other):
        return self.similarity < other.similarity

    @property
    def json(self):
        return dict(id=self.id, similarity=self.similarity)

    def __str__(self):
        return str(self.json)

    __repr__ = __str__


from std.combinatorics import TopKHeap
def retrieval(latex, topk=100):

    similarity = embeddings @ torch.from_numpy(instance.encode(latex)).to(device)
    searchItems = [SearchItem(id, sim.item()) for id, sim in zip(ids, similarity)]

    topKHeap = TopKHeap(topk)
    for item in searchItems:
        topKHeap.push(item)
    return [item.json for item in topKHeap.topk()]

def prepare_embedding():
    data = [[*args] for args in MySQL.instance.select('PatentMathIR')]

    latexes = [latex for id, latex, mathml, offset, patent_id, embedding, training in data]
    embeddings = instance.encode(latexes, batch_size=512)
    embeddings = embeddings.tolist()
    for args, embedding in zip(data, embeddings):
        args[-2] = embedding

    rowcount = MySQL.instance.load_data('PatentMathIR', data, replace=True)
    print('rowcount =', rowcount)

if __name__ == '__main__':
    # res = retrieval('{K}_{k,\frac{d}{2} + i} \cos \left(b^{- \frac{i}{d}} \left(k - t\right)\right)')
    # print(res)
    prepare_embedding()
