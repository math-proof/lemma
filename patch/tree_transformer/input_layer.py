"""Input layer: turn each AST node's head string into a node embedding.

A node is `{ head, args }`. An internal node is a Lean* constructor, and its
embedding is a lookup-table row for that class. A leaf holds source text:
a variable name, a function name, a string, or a digits constant. That head
is split into NLP tokens, those tokens are embedded, and a GRU reads the
sequence. The last hidden state is the leaf embedding.
"""

from __future__ import annotations

import json
import re
from pathlib import Path

import torch
from torch import Tensor, nn
from torch.nn.utils.rnn import pack_padded_sequence

from .lean_types import NUM_TYPES, is_constructor_head, type_of_head

PAD = "<pad>"
UNK = "<unk>"

# Words, numbers, and runs of symbols. Underscores separate pieces.
_PIECE = re.compile(r"[^\W\d_]+|\d+|[^\w\s]+", re.UNICODE)
# CamelCase and acronym boundaries inside a word.
_CAMEL = re.compile(r"[A-Z]+(?=[A-Z][a-z])|[A-Z]?[a-z]+|[A-Z]+|\d+")


def tokenize_head(head: str) -> list[str]:
    """Split one head string into NLP tokens.

    `LeanColon` -> [`Lean`, `Colon`]
    `h_tail` -> [`h`, `tail`]
    `AddMonoidWithOne` -> [`Add`, `Monoid`, `With`, `One`]
    `α` -> [`α`]
    """
    if head is None:
        return [UNK]
    text = str(head)
    tokens: list[str] = []
    for piece in _PIECE.findall(text):
        if piece[0].isdigit() or not (piece[0].isalnum() or piece[0] == "_"):
            # A number, or a symbol run such as `→`. Keep it whole.
            if piece[0].isalnum():
                tokens.append(piece)
            else:
                tokens.extend(piece)
            continue
        parts = _CAMEL.findall(piece)
        tokens.extend(parts or [piece])
    return tokens or [UNK]


class HeadVocabulary:
    """Token vocabulary for head strings."""

    def __init__(self, tokens: list[str] | None = None):
        self.itos = [PAD, UNK]
        self.stoi = {PAD: 0, UNK: 1}
        for token in tokens or []:
            self.add(token)

    def add(self, token: str) -> int:
        if token not in self.stoi:
            self.stoi[token] = len(self.itos)
            self.itos.append(token)
        return self.stoi[token]

    def __len__(self) -> int:
        return len(self.itos)

    def encode(self, tokens: list[str]) -> list[int]:
        unk = self.stoi[UNK]
        return [self.stoi.get(token, unk) for token in tokens]

    @classmethod
    def from_heads(cls, heads: list[str]) -> "HeadVocabulary":
        vocab = cls()
        for head in heads:
            for token in tokenize_head(head):
                vocab.add(token)
        return vocab

    def save(self, path: str | Path) -> None:
        Path(path).write_text(json.dumps(self.itos, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    @classmethod
    def load(cls, path: str | Path) -> "HeadVocabulary":
        itos = json.loads(Path(path).read_text(encoding="utf-8"))
        vocab = cls()
        vocab.itos = list(itos)
        vocab.stoi = {token: i for i, token in enumerate(vocab.itos)}
        return vocab


def walk_heads(node) -> list[str]:
    """Collect head strings of a `{ head, args }` tree, preorder."""
    if node is None:
        return []
    if not isinstance(node, dict):
        return [str(node)]
    heads = [node.get("head", UNK)]
    for child in node.get("args") or []:
        heads.extend(walk_heads(child))
    return heads


def vocabulary_from_jsonl(path: str | Path) -> HeadVocabulary:
    heads: list[str] = []
    with Path(path).open(encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            record = json.loads(line)
            heads.extend(walk_heads(record.get("tree")))
    return HeadVocabulary.from_heads(heads)


def flatten_tree(node) -> tuple[list[str], list[int], list[int]]:
    """Preorder heads, parent indices, and sibling child indices.

    The root has parent -1 and child index -1.
    """
    heads: list[str] = []
    parent: list[int] = []
    child_index: list[int] = []

    def visit(current, parent_id: int, index: int) -> None:
        node_id = len(heads)
        if current is None:
            heads.append(UNK)
            children = []
        elif isinstance(current, dict):
            heads.append(current.get("head", UNK))
            children = current.get("args") or []
        else:
            heads.append(str(current))
            children = []
        parent.append(parent_id)
        child_index.append(index)
        for i, child in enumerate(children):
            visit(child, node_id, i)

    visit(node, -1, -1)
    return heads, parent, child_index


class NodeInputLayer(nn.Module):
    """Node embedding: lookup table for constructors, GRU for leaf text.

    An internal node uses `lookup[type_id]`, where `type_id` is its Lean* class.
    A leaf whose head is source text, such as a name or a digits constant,
    uses the GRU over the tokenized head.
    """

    def __init__(
        self,
        vocab_size: int,
        embed_dim: int = 64,
        token_dim: int = 32,
        num_layers: int = 1,
        dropout: float = 0.0,
        padding_idx: int = 0,
        num_types: int = NUM_TYPES,
    ):
        super().__init__()
        if vocab_size < 2:
            raise ValueError("vocab_size must include pad and unk")
        if num_types < 1:
            raise ValueError("num_types must be positive")
        self.embed_dim = embed_dim
        self.num_types = num_types
        self.lookup = nn.Embedding(num_types, embed_dim)
        self.padding_idx = padding_idx
        self.token_embed = nn.Embedding(vocab_size, token_dim, padding_idx=padding_idx)
        self.gru = nn.GRU(
            input_size=token_dim,
            hidden_size=embed_dim,
            num_layers=num_layers,
            batch_first=True,
            dropout=dropout if num_layers > 1 else 0.0,
        )

    def forward(
        self,
        token_ids: Tensor,
        lengths: Tensor,
        type_ids: Tensor | None = None,
        leaf: Tensor | None = None,
    ) -> Tensor:
        """token_ids (M, T), lengths (M,). Returns (M, embed_dim).

        leaf (M,) is true on leaves that use the GRU. type_ids (M,) selects
        the lookup row for the other nodes. If leaf is omitted, every node
        is treated as a leaf and goes through the GRU, which keeps old callers
        working only when they do not pass the split.
        """
        if token_ids.dim() != 2:
            raise ValueError("token_ids must have shape (M, T)")
        lengths = lengths.to(dtype=torch.long).clamp_min(1)
        if leaf is None:
            return self._gru(token_ids, lengths)
        leaf = leaf.to(dtype=torch.bool).reshape(-1)
        if type_ids is None:
            raise ValueError("type_ids is required when leaf is given")
        type_ids = type_ids.to(dtype=torch.long).reshape(-1)
        out = self.lookup(type_ids.clamp(min=0, max=self.num_types - 1))
        if bool(leaf.any()):
            gru_out = self._gru(token_ids[leaf], lengths[leaf])
            out = out.clone()
            out[leaf] = gru_out
        return out

    def _gru(self, token_ids: Tensor, lengths: Tensor) -> Tensor:
        embedded = self.token_embed(token_ids)
        packed = pack_padded_sequence(
            embedded,
            lengths.cpu(),
            batch_first=True,
            enforce_sorted=False,
        )
        _, hidden = self.gru(packed)
        return hidden[-1]

    def encode_heads(self, heads: list[str], vocab: HeadVocabulary, device=None) -> Tensor:
        """Encode a flat list of head strings. Returns (len(heads), embed_dim)."""
        sequences = [vocab.encode(tokenize_head(head)) for head in heads]
        if not sequences:
            return self.token_embed.weight.new_zeros(0, self.embed_dim)
        width = max(len(seq) for seq in sequences)
        ids = torch.full((len(sequences), width), self.padding_idx, dtype=torch.long)
        lengths = torch.empty(len(sequences), dtype=torch.long)
        for i, seq in enumerate(sequences):
            if not seq:
                seq = [vocab.stoi[UNK]]
            ids[i, : len(seq)] = torch.tensor(seq, dtype=torch.long)
            lengths[i] = len(seq)
        if device is None:
            device = self.token_embed.weight.device
        return self.forward(ids.to(device), lengths.to(device))

    def encode_tree(self, tree, vocab: HeadVocabulary, device=None) -> dict[str, Tensor]:
        """Encode one `{ head, args }` tree into classifier inputs for batch size 1."""
        heads, parent, child_index = flatten_tree(tree)
        features = self.encode_heads(heads, vocab, device=device).unsqueeze(0)
        dev = features.device
        n = len(heads)
        return {
            "features": features,
            "parent": torch.tensor(parent, dtype=torch.long, device=dev).unsqueeze(0),
            "child_index": torch.tensor(child_index, dtype=torch.long, device=dev).unsqueeze(0),
            "mask": torch.ones(1, n, dtype=torch.bool, device=dev),
            "heads": heads,
        }
