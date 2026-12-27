"""Transformer classifier with recurrent tree positional embeddings.

This module is a Hugging Face `transformers` architecture:
`tree_transformer.model.TreeTransformerClassifier`.
"""

from __future__ import annotations

import torch
from torch import Tensor, nn
from transformers import PretrainedConfig, PreTrainedModel
from transformers.modeling_outputs import SequenceClassifierOutput

from .embed import TreePositionEmbedding
from .lean_types import NUM_TYPES
from .sections import LEMMA_SECTIONS


class TreeTransformerConfig(PretrainedConfig):
    """Config for `TreeTransformerClassifier`, stored as `config.json`."""

    model_type = "tree_transformer"

    def __init__(
        self,
        in_features: int = 64,
        num_classes: int | None = None,
        num_labels: int | None = None,
        d_model: int = 64,
        hidden_size: int | None = None,
        pos_dim: int | None = None,
        max_children: int = 8,
        nhead: int = 4,
        num_attention_heads: int | None = None,
        num_layers: int = 2,
        num_hidden_layers: int | None = None,
        dim_feedforward: int = 128,
        intermediate_size: int | None = None,
        dropout: float = 0.1,
        eps: float = 1e-3,
        activation: str | None = None,
        pooling: str = "mean",
        vocab_size: int = 8,
        num_types: int = NUM_TYPES,
        max_position_embeddings: int = 512,
        tie_word_embeddings: bool = False,
        pad_token_id: int = 0,
        **kwargs,
    ):
        if num_classes is not None:
            num_labels = num_classes
        # Preserve the row order of saved classifiers, including retired labels.
        labels = kwargs.get("id2label")
        if labels is None and kwargs.get("label2id") is not None:
            labels = {int(i): name for name, i in kwargs["label2id"].items()}
        if labels is None and num_labels in (None, len(LEMMA_SECTIONS)):
            labels = dict(enumerate(LEMMA_SECTIONS))
        if labels is not None:
            kwargs["id2label"] = labels
            kwargs["label2id"] = {name: int(i) for i, name in labels.items()}
            num_labels = len(labels)
        if hidden_size is not None:
            d_model = hidden_size
        if pos_dim is None:
            pos_dim = d_model
        if num_attention_heads is not None:
            nhead = num_attention_heads
        if num_hidden_layers is not None:
            num_layers = num_hidden_layers
        if intermediate_size is not None:
            dim_feedforward = intermediate_size
        hidden_size = d_model
        assert pos_dim == d_model == hidden_size
        self.in_features = in_features
        self.num_classes = num_labels
        self.d_model = d_model
        self.pos_dim = pos_dim
        self.max_children = max_children
        self.nhead = nhead
        self.num_layers = num_layers
        self.dim_feedforward = dim_feedforward
        self.dropout = dropout
        self.eps = eps
        self.activation = activation
        self.pooling = pooling
        self.num_types = num_types
        super().__init__(
            num_labels=num_labels,
            vocab_size=vocab_size,
            pad_token_id=pad_token_id,
            tie_word_embeddings=tie_word_embeddings,
            **kwargs,
        )
        self.hidden_size = d_model
        self.num_attention_heads = nhead
        self.num_hidden_layers = num_layers
        self.intermediate_size = dim_feedforward
        self.max_position_embeddings = max_position_embeddings


class TreeTransformerClassifier(PreTrainedModel):
    """Classify a tree.

    The absolute tree positional embedding is added to the node embedding
    once, before the first encoder layer, as in Shiv and Quirk.
    `pos_dim`, `d_model`, and `hidden_size` are the same width.

    The relative UD-path embedding is added to the keys and to the values.
    It depends on the query-key pair, so the addition is done inside attention.

    Self-Attention with Relative Position Representations
    (https://arxiv.org/abs/1803.02155)
    """

    config_class = TreeTransformerConfig
    base_model_prefix = "tree_transformer"

    def __init__(self, config: TreeTransformerConfig | None = None, **kwargs):
        if config is None:
            config = TreeTransformerConfig(**kwargs)
        elif kwargs:
            raise TypeError("pass either a TreeTransformerConfig or constructor keywords")
        super().__init__(config)
        in_features = config.in_features
        num_classes = config.num_labels
        d_model = config.d_model
        pos_dim = config.pos_dim
        max_children = config.max_children
        nhead = config.nhead
        num_layers = config.num_layers
        dim_feedforward = config.dim_feedforward
        dropout = config.dropout
        eps = config.eps
        activation = config.activation
        pooling = config.pooling
        hidden_size = config.hidden_size
        assert pos_dim == d_model == hidden_size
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
            num_types=config.num_types,
        )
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
        self.score = nn.Linear(d_model, num_classes)
        self.post_init()

    @property
    def head(self):
        return self.score

    def forward(
        self,
        input_ids: Tensor | None = None,
        attention_mask: Tensor | None = None,
        features: Tensor | None = None,
        parent: Tensor | None = None,
        child_index: Tensor | None = None,
        mask: Tensor | None = None,
        type_ids: Tensor | None = None,
        labels: Tensor | None = None,
        return_dict: bool | None = None,
        **kwargs,
    ) -> SequenceClassifierOutput | tuple:
        """Return sequence-classification logits.

        Tree batches use `features` `(B, N, F)`, `parent`/`child_index`/`mask`
        `(B, N)`. `core.AutoModel.forward` passes `input_ids` and
        `attention_mask`; those fill `type_ids` and `mask` when the tree
        tensors are supplied as keyword arguments.

        A legacy call `model(features, parent, child_index, mask)` is also
        accepted: a 3-D first argument is treated as `features`.
        """
        if (
            features is None
            and input_ids is not None
            and input_ids.dim() == 3
            and parent is None
            and attention_mask is not None
        ):
            features = input_ids
            parent = attention_mask
            child_index = kwargs.pop("child_index", child_index)
            mask = kwargs.pop("mask", mask)
            input_ids = None
            attention_mask = None
        if features is None:
            features = kwargs.pop("inputs_embeds", None)
        if mask is None:
            mask = attention_mask
        if type_ids is None:
            type_ids = input_ids
        if features is None or parent is None or child_index is None or mask is None:
            raise ValueError(
                "TreeTransformerClassifier.forward needs features, parent, child_index, and mask"
            )
        logits = self._logits(features, parent, child_index, mask, type_ids)
        loss = None
        if labels is not None:
            loss = nn.functional.cross_entropy(logits, labels)
        if return_dict is None:
            return_dict = self.config.use_return_dict
        if not return_dict:
            output = (logits,)
            return ((loss,) + output) if loss is not None else output
        return SequenceClassifierOutput(loss=loss, logits=logits)

    def _logits(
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
        h = self.input_proj(features) + pos
        h = h.masked_fill(~mask.unsqueeze(-1), 0)
        relative = self._relative_embedding(parent, child_index, mask, type_ids)
        for layer in self.layers:
            h = self._layer(layer, h, mask, relative)
        h = self.norm(h)
        pooled = self._pool(h, parent, mask)
        return self.score(pooled)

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
        """Relative tree embedding for each query-key pair, shape (B, N, N, hidden_dim)."""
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
