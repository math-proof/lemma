"""Transformer classifier with recurrent tree positional embeddings."""

from __future__ import annotations

import torch
from torch import Tensor, nn

from .embed import TreePositionEmbedding


class TreeTransformerClassifier(nn.Module):
    """Classify a tree.

    The absolute tree positional embedding is projected to the model width
    when the widths differ, then added to the node embedding once, before
    the first encoder layer, as in Shiv and Quirk.

    The relative UD-path embedding is added to the keys and to the values.
    It depends on the query-key pair, so the addition is done inside attention.

    Self-Attention with Relative Position Representations
    (https://arxiv.org/abs/1803.02155)
    """

    def __init__(
        self,
        in_features: int,
        num_classes: int,
        d_model: int = 64,
        pos_dim: int = 32,
        max_children: int = 8,
        nhead: int = 4,
        num_layers: int = 2,
        dim_feedforward: int = 128,
        dropout: float = 0.1,
        eps: float = 1e-3,
        activation: str | None = None,
        pooling: str = "mean",
    ):
        super().__init__()
        if d_model % nhead != 0:
            raise ValueError("d_model must be divisible by nhead")
        if pooling not in ("mean", "root"):
            raise ValueError("pooling must be 'mean' or 'root'")
        self.pooling = pooling
        self.nhead = nhead
        self.input_proj = nn.Linear(in_features, d_model)
        self.tree_pos = TreePositionEmbedding(
            dim=pos_dim,
            max_children=max_children,
            eps=eps,
            activation=activation,
        )
        self.pos_proj = nn.Identity() if pos_dim == d_model else nn.Linear(pos_dim, d_model)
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
        self.head = nn.Linear(d_model, num_classes)
        self.rel_lift = nn.Identity() if pos_dim == d_model else nn.Linear(pos_dim, d_model)

    def forward(
        self,
        features: Tensor,
        parent: Tensor,
        child_index: Tensor,
        mask: Tensor,
        type_ids: Tensor | None = None,
    ) -> Tensor:
        """features (B, N, F), parent/child_index/mask (B, N). Returns logits (B, C).

        type_ids (B, N) is the Lean* class of each node. If omitted, every node
        is treated as type 0.
        """
        mask = mask.to(dtype=torch.bool)
        pos = self.tree_pos.absolute(parent, child_index, mask, type_ids)
        h = self.input_proj(features) + self.pos_proj(pos)
        h = h.masked_fill(~mask.unsqueeze(-1), 0)
        relative = self.rel_lift(self._relative_embedding(parent, child_index, mask, type_ids))
        for layer in self.layers:
            h = self._layer(layer, h, mask, relative)
        h = self.norm(h)
        pooled = self._pool(h, parent, mask)
        return self.head(pooled)

    def _pool(self, h: Tensor, parent: Tensor, mask: Tensor) -> Tensor:
        if self.pooling == "mean":
            weights = mask.to(h.dtype).unsqueeze(-1)
            denom = weights.sum(dim=1).clamp_min(1)
            return (h * weights).sum(dim=1) / denom
        roots = mask & (parent < 0)
        # One root per tree is expected. Average if several are marked.
        weights = roots.to(h.dtype).unsqueeze(-1)
        denom = weights.sum(dim=1).clamp_min(1)
        return (h * weights).sum(dim=1) / denom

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
        relative = self.tree_pos.root.new_zeros(bsz, n, n, self.tree_pos.dim)
        for b in range(bsz):
            nodes = mask[b].nonzero(as_tuple=True)[0].tolist()
            types = None if type_ids is None else type_ids[b]
            for i in nodes:
                for j in nodes:
                    relative[b, i, j] = self.tree_pos.relative_path_embedding(
                        parent[b], child_index[b], i, j, types
                    )
        return relative

    def _layer(
        self,
        layer: nn.TransformerEncoderLayer,
        src: Tensor,
        mask: Tensor,
        relative: Tensor,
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
        relative: Tensor,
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
        rel = relative.view(bsz, n, n, heads, head_dim).permute(0, 3, 1, 2, 4)
        k_pair = k.unsqueeze(2) + rel
        v_pair = v.unsqueeze(2) + rel
        scores = torch.einsum("bhid,bhijd->bhij", q, k_pair) / (head_dim ** 0.5)
        scores = scores.masked_fill(~mask[:, None, None, :], -1e9)
        weights = torch.softmax(scores, dim=-1)
        weights = nn.functional.dropout(weights, p=attn.dropout, training=self.training)
        out = torch.einsum("bhij,bhijd->bhid", weights, v_pair)
        out = out.transpose(1, 2).contiguous().view(bsz, n, dim)
        return attn.out_proj(out)

    def auxiliary_loss(
        self,
        parent: Tensor,
        child_index: Tensor,
        mask: Tensor,
        reg_weight: float = 1e-4,
    ) -> Tensor:
        return reg_weight * self.tree_pos.regularization()
