"""Embedding, encoder, and output layers for the lemma tree classifier.

- TreeEmbeddingLayer: lookup-table node embedding for constructors, GRU for leaf text, plus absolute tree position embedding.
- TransformerEncodeLayer: a stack of PyTorch transformer encoder layers.
- CategoricalOutput: pool the encoded nodes and predict class logits.
- LemmaTreeClassifier: the three layers in order.
"""

from __future__ import annotations

import torch
from torch import Tensor, nn

from .embed import TreePositionEmbedding
from .input_layer import HeadVocabulary, NodeInputLayer, flatten_tree, tokenize_head
from .lean_types import is_constructor_head, type_of_head


class TreeEmbeddingLayer(nn.Module):
    """embedding = node embedding + tree position embedding.

    An internal constructor uses a lookup table. A leaf whose head is source text uses the GRU.
    The tree position embedding is the absolute recurrent embedding.
    Each is projected to `d_model` before they are added.
    """

    def __init__(
        self,
        vocab_size: int,
        d_model: int = 64,
        node_dim: int = 64,
        token_dim: int = 32,
        pos_dim: int = 32,
        max_children: int = 32,
        gru_layers: int = 1,
        eps: float = 1e-3,
        activation: str | None = None,
    ):
        super().__init__()
        self.d_model = d_model
        self.node = NodeInputLayer(
            vocab_size,
            embed_dim=node_dim,
            token_dim=token_dim,
            num_layers=gru_layers,
        )
        self.tree_pos = TreePositionEmbedding(
            dim=pos_dim,
            max_children=max_children,
            eps=eps,
            activation=activation,
        )
        self.node_proj = nn.Identity() if node_dim == d_model else nn.Linear(node_dim, d_model)
        self.pos_proj = nn.Identity() if pos_dim == d_model else nn.Linear(pos_dim, d_model)

    def forward(
        self,
        token_ids: Tensor,
        lengths: Tensor,
        parent: Tensor,
        child_index: Tensor,
        mask: Tensor,
        type_ids: Tensor | None = None,
        leaf: Tensor | None = None,
    ) -> Tensor:
        """token_ids (B, N, T), lengths/parent/child_index/mask (B, N).

        type_ids (B, N) is the Lean* class of each node. If omitted, every
        node is treated as type 0.
        leaf (B, N) is true on leaves whose head is source text. Those nodes
        use the GRU. The others use the lookup table. If leaf is omitted,
        every node uses the GRU.
        Returns (B, N, d_model). Padded nodes are zero.
        """
        mask = mask.to(dtype=torch.bool)
        bsz, n, width = token_ids.shape
        flat_types = None if type_ids is None else type_ids.reshape(bsz * n)
        flat_leaf = None if leaf is None else leaf.reshape(bsz * n)
        node = self.node(
            token_ids.reshape(bsz * n, width),
            lengths.reshape(bsz * n),
            flat_types,
            flat_leaf,
        )
        node = node.reshape(bsz, n, -1)
        pos = self.tree_pos.absolute(parent, child_index, mask, type_ids)
        h = self.node_proj(node) + self.pos_proj(pos)
        return h.masked_fill(~mask.unsqueeze(-1), 0)


class TransformerEncodeLayer(nn.Module):
    """Stack of PyTorch transformer encoder layers.

    The relative tree-position embedding is added to the keys and values:
    K' and V' are that relative vector, lifted to the model width when needed.
    K[j] becomes K[j] + K'[i, j] and V[j] becomes V[j] + V'[i, j] for query i.
    The relative vector depends on the query, so this addition is done inside
    attention. A single K shared by every query cannot hold it.

    Self-Attention with Relative Position Representations
    (https://arxiv.org/abs/1803.02155)
    """

    def __init__(
        self,
        d_model: int = 64,
        nhead: int = 4,
        num_layers: int = 2,
        dim_feedforward: int = 128,
        dropout: float = 0.1,
        pos_dim: int | None = None,
    ):
        super().__init__()
        if d_model % nhead != 0:
            raise ValueError("d_model must be divisible by nhead")
        self.d_model = d_model
        self.nhead = nhead
        self.dropout = dropout
        if pos_dim is None:
            pos_dim = d_model
        self.rel_lift = nn.Identity() if pos_dim == d_model else nn.Linear(pos_dim, d_model)
        self.layers = nn.ModuleList(
            [
                nn.TransformerEncoderLayer(
                    d_model=d_model,
                    nhead=nhead,
                    dim_feedforward=dim_feedforward,
                    dropout=dropout,
                    batch_first=True,
                    norm_first=True,
                )
                for _ in range(num_layers)
            ]
        )
        self.norm = nn.LayerNorm(d_model)

    def forward(self, hidden: Tensor, mask: Tensor, relative: Tensor | None = None) -> Tensor:
        """hidden (B, N, d_model), mask (B, N) true on real nodes.

        relative is (B, N, N, pos_dim), the relative embedding from query i to key j.
        """
        mask = mask.to(dtype=torch.bool)
        h = hidden
        rel = None if relative is None else self.rel_lift(relative)
        for layer in self.layers:
            h = self._layer(layer, h, mask, rel)
        h = self.norm(h)
        return h.masked_fill(~mask.unsqueeze(-1), 0)

    def _layer(
        self,
        layer: nn.TransformerEncoderLayer,
        src: Tensor,
        mask: Tensor,
        relative: Tensor | None,
    ) -> Tensor:
        x = layer.norm1(src)
        src = src + layer.dropout1(self._attention(layer, x, mask, relative))
        x = layer.norm2(src)
        ff = layer.linear2(layer.dropout(layer.activation(layer.linear1(x))))
        return src + layer.dropout2(ff)

    def _attention(
        self,
        layer: nn.TransformerEncoderLayer,
        x: Tensor,
        mask: Tensor,
        relative: Tensor | None,
    ) -> Tensor:
        attn = layer.self_attn
        bsz, n, dim = x.shape
        qkv = nn.functional.linear(x, attn.in_proj_weight, attn.in_proj_bias)
        q, k, v = qkv.chunk(3, dim=-1)
        heads = self.nhead
        head_dim = dim // heads
        q = q.view(bsz, n, heads, head_dim).transpose(1, 2)
        k = k.view(bsz, n, heads, head_dim).transpose(1, 2)
        v = v.view(bsz, n, heads, head_dim).transpose(1, 2)
        if relative is None:
            k_pair = k.unsqueeze(2).expand(bsz, heads, n, n, head_dim)
            v_pair = v.unsqueeze(2).expand(bsz, heads, n, n, head_dim)
        else:
            rel = relative.view(bsz, n, n, heads, head_dim).permute(0, 3, 1, 2, 4)
            # K += K' and V += V', with K' and V' the relative embedding of the pair.
            k_pair = k.unsqueeze(2) + rel
            v_pair = v.unsqueeze(2) + rel
        scores = torch.einsum("bhid,bhijd->bhij", q, k_pair) / (head_dim ** 0.5)
        scores = scores.masked_fill(~mask[:, None, None, :], -1e9)
        weights = torch.softmax(scores, dim=-1)
        weights = nn.functional.dropout(weights, p=attn.dropout, training=self.training)
        out = torch.einsum("bhij,bhijd->bhid", weights, v_pair)
        out = out.transpose(1, 2).contiguous().view(bsz, n, dim)
        return attn.out_proj(out)


class CategoricalOutput(nn.Module):
    """Categorical classifier over the encoded tree.

    Mean-pools real nodes, then a linear layer produces one logit per class.
    """

    def __init__(self, d_model: int, num_classes: int, pooling: str = "mean"):
        super().__init__()
        if pooling not in ("mean", "root"):
            raise ValueError("pooling must be 'mean' or 'root'")
        if num_classes < 2:
            raise ValueError("num_classes must be at least 2")
        self.pooling = pooling
        self.classifier = nn.Linear(d_model, num_classes)

    def forward(self, hidden: Tensor, parent: Tensor, mask: Tensor) -> Tensor:
        """hidden (B, N, d_model). Returns logits (B, num_classes)."""
        mask = mask.to(dtype=torch.bool)
        if self.pooling == "mean":
            weights = mask.to(hidden.dtype).unsqueeze(-1)
        else:
            weights = (mask & (parent < 0)).to(hidden.dtype).unsqueeze(-1)
        denom = weights.sum(dim=1).clamp_min(1)
        pooled = (hidden * weights).sum(dim=1) / denom
        return self.classifier(pooled)


def collate_trees(trees: list, vocab: HeadVocabulary) -> dict[str, Tensor]:
    """Pad a batch of `{ head, args }` trees.

    Returns token_ids (B, N, T), lengths, parent, child_index, type_ids, leaf, mask.
    """
    if not trees:
        raise ValueError("trees must be non-empty")
    flat = [flatten_tree(tree) for tree in trees]
    max_nodes = max(len(heads) for heads, _, _ in flat)
    sequences = []
    max_tokens = 1
    for heads, _, _ in flat:
        encoded = [vocab.encode(tokenize_head(head)) or [vocab.stoi["<unk>"]] for head in heads]
        sequences.append(encoded)
        max_tokens = max(max_tokens, max(len(seq) for seq in encoded))

    bsz = len(trees)
    token_ids = torch.zeros(bsz, max_nodes, max_tokens, dtype=torch.long)
    lengths = torch.ones(bsz, max_nodes, dtype=torch.long)
    parent = torch.full((bsz, max_nodes), -1, dtype=torch.long)
    child_index = torch.full((bsz, max_nodes), -1, dtype=torch.long)
    type_ids = torch.zeros(bsz, max_nodes, dtype=torch.long)
    leaf = torch.zeros(bsz, max_nodes, dtype=torch.bool)
    mask = torch.zeros(bsz, max_nodes, dtype=torch.bool)
    for b, ((heads, parents, children), encoded) in enumerate(zip(flat, sequences)):
        n = len(heads)
        mask[b, :n] = True
        parent[b, :n] = torch.tensor(parents, dtype=torch.long)
        child_index[b, :n] = torch.tensor(children, dtype=torch.long)
        type_ids[b, :n] = torch.tensor([type_of_head(head) for head in heads], dtype=torch.long)
        leaf[b, :n] = torch.tensor([not is_constructor_head(head) for head in heads], dtype=torch.bool)
        for i, seq in enumerate(encoded):
            token_ids[b, i, : len(seq)] = torch.tensor(seq, dtype=torch.long)
            lengths[b, i] = len(seq)
    return {
        "token_ids": token_ids,
        "lengths": lengths,
        "parent": parent,
        "child_index": child_index,
        "type_ids": type_ids,
        "leaf": leaf,
        "mask": mask,
    }


class LemmaTreeClassifier(nn.Module):
    """Node-plus-position embedding, PyTorch transformer stack, categorical head."""

    def __init__(
        self,
        vocab_size: int,
        num_classes: int,
        d_model: int = 64,
        node_dim: int = 64,
        token_dim: int = 32,
        pos_dim: int = 32,
        max_children: int = 32,
        nhead: int = 4,
        num_layers: int = 2,
        dim_feedforward: int = 128,
        dropout: float = 0.1,
        pooling: str = "mean",
        eps: float = 1e-3,
        activation: str | None = None,
    ):
        super().__init__()
        self.embedding = TreeEmbeddingLayer(
            vocab_size,
            d_model=d_model,
            node_dim=node_dim,
            token_dim=token_dim,
            pos_dim=pos_dim,
            max_children=max_children,
            eps=eps,
            activation=activation,
        )
        self.encoder = TransformerEncodeLayer(
            d_model=d_model,
            nhead=nhead,
            num_layers=num_layers,
            dim_feedforward=dim_feedforward,
            dropout=dropout,
            pos_dim=pos_dim,
        )
        self.output = CategoricalOutput(d_model, num_classes, pooling=pooling)

    def forward(
        self,
        token_ids: Tensor,
        lengths: Tensor,
        parent: Tensor,
        child_index: Tensor,
        mask: Tensor,
        type_ids: Tensor | None = None,
        leaf: Tensor | None = None,
    ) -> Tensor:
        hidden = self.embedding(
            token_ids, lengths, parent, child_index, mask, type_ids, leaf
        )
        relative = self._relative_embedding(parent, child_index, mask, type_ids)
        hidden = self.encoder(hidden, mask, relative)
        return self.output(hidden, parent, mask)

    def _relative_embedding(
        self,
        parent: Tensor,
        child_index: Tensor,
        mask: Tensor,
        type_ids: Tensor | None = None,
    ) -> Tensor:
        """Relative tree embedding for each query-key pair, shape (B, N, N, pos_dim)."""
        mask = mask.to(dtype=torch.bool)
        bsz, n = parent.shape
        tree_pos = self.embedding.tree_pos
        relative = tree_pos.root.new_zeros(bsz, n, n, tree_pos.dim)
        for b in range(bsz):
            nodes = mask[b].nonzero(as_tuple=True)[0].tolist()
            types = None if type_ids is None else type_ids[b]
            for i in nodes:
                for j in nodes:
                    relative[b, i, j] = tree_pos.relative_path_embedding(
                        parent[b], child_index[b], i, j, types
                    )
        return relative

    def auxiliary_loss(
        self,
        parent: Tensor,
        child_index: Tensor,
        mask: Tensor,
        reg_weight: float = 1e-4,
    ) -> Tensor:
        return reg_weight * self.embedding.tree_pos.regularization()
