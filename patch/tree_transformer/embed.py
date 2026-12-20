"""Recurrent tree positional embeddings with fixed width.

Removes the maximum-depth stack of Shiv and Quirk (NeurIPS 2019).

Novel positional encodings to enable tree-based transformers
(https://proceedings.neurips.cc/paper_files/paper/2019/file/6e0917469214d8fbd8c517dcdc6b8dcf-Paper.pdf)

The root embedding has shape (d,).

The tree has two kinds of directed edges:
- parent to its first child, map D
- child to its right sibling, map S

Each map is typed by the endpoint Lean* classes. With K = 232 classes,
a full table would have K * K matrices. Instead each weight is the product
of an input-type factor and an output-type factor:

    weight of D = I_d[t_i] @ O_d[t_o]
    weight of S = I_s[t_i] @ O_s[t_o]

t_i is the type of the source node and t_o is the type of the target node.
The written proposal indexed both factors by t_i; the output factor is
indexed by t_o so that the map depends on both endpoints.

A product of two matrices is not automatically invertible. Each factor is
an orthogonal matrix, the Cayley transform of a skew-symmetric matrix.
The product of orthogonal matrices is orthogonal, hence invertible, and
its inverse is its transpose. An optional activation must itself be
invertible (leaky ReLU). The upward map is the inverse of the current
typed edge map; it is not a separate parameter.

The sibling bias has a strictly positive first coordinate, so a sibling
step is not the identity.
"""

from __future__ import annotations

import torch
from torch import Tensor, nn
import torch.nn.functional as F

from .lean_types import NUM_TYPES


class TreePositionEmbedding(nn.Module):
    def __init__(
        self,
        dim: int,
        max_children: int,
        eps: float = 1e-3,
        activation: str | None = None,
        negative_slope: float = 0.01,
        num_types: int = NUM_TYPES,
    ):
        super().__init__()
        if dim < 1 or max_children < 1:
            raise ValueError("dim and max_children must be positive")
        if num_types < 1:
            raise ValueError("num_types must be positive")
        if eps <= 0:
            raise ValueError("eps must be > 0")
        if activation not in (None, "leaky_relu"):
            raise ValueError("activation must be None or 'leaky_relu'")
        if activation == "leaky_relu" and negative_slope <= 0:
            raise ValueError("leaky ReLU slope must be > 0 to be invertible")
        self.dim = dim
        # Kept so existing callers can still pass max_children. It is not a cap.
        self.max_children = max_children
        self.eps = eps
        self.activation = activation
        self.negative_slope = negative_slope
        self.num_types = num_types
        self.root = nn.Parameter(torch.randn(dim) * 0.02)
        scale = 0.1
        self.I_d = nn.Parameter(torch.randn(num_types, dim, dim) * scale)
        self.O_d = nn.Parameter(torch.randn(num_types, dim, dim) * scale)
        self.I_s = nn.Parameter(torch.randn(num_types, dim, dim) * scale)
        self.O_s = nn.Parameter(torch.randn(num_types, dim, dim) * scale)
        self.b = nn.Parameter(torch.zeros(dim))
        self.sibling_bias = nn.Parameter(torch.zeros(dim))
        self.sibling_shift = nn.Parameter(torch.zeros(()))

    def _orthogonal_factors(self, a: Tensor) -> Tensor:
        """Cayley transform of skew(a), shape (K, d, d), each slice orthogonal."""
        skew = a - a.transpose(-1, -2)
        eye = torch.eye(self.dim, device=a.device, dtype=a.dtype).expand_as(skew)
        return torch.linalg.solve(eye + skew, eye - skew)

    def input_factor_d(self) -> Tensor:
        return self._orthogonal_factors(self.I_d)

    def output_factor_d(self) -> Tensor:
        return self._orthogonal_factors(self.O_d)

    def input_factor_s(self) -> Tensor:
        return self._orthogonal_factors(self.I_s)

    def output_factor_s(self) -> Tensor:
        return self._orthogonal_factors(self.O_s)

    def weight_d(self, t_in: Tensor, t_out: Tensor) -> Tensor:
        """I_d[t_i] @ O_d[t_o], shape (E, d, d)."""
        return self.input_factor_d()[t_in] @ self.output_factor_d()[t_out]

    def weight_s(self, t_in: Tensor, t_out: Tensor) -> Tensor:
        """I_s[t_i] @ O_s[t_o], shape (E, d, d)."""
        return self.input_factor_s()[t_in] @ self.output_factor_s()[t_out]

    def sibling_bias_vector(self) -> Tensor:
        """Sibling bias whose first coordinate is strictly positive."""
        bias = self.sibling_bias
        first = F.softplus(self.sibling_shift) + self.eps
        return torch.cat([first.reshape(1), bias[1:]], dim=0)

    def _activate(self, z: Tensor) -> Tensor:
        if self.activation is None:
            return z
        return F.leaky_relu(z, negative_slope=self.negative_slope)

    def _activate_inverse(self, y: Tensor) -> Tensor:
        if self.activation is None:
            return y
        slope = self.negative_slope
        return torch.where(y >= 0, y, y / slope)

    def _types(self, types: Tensor | int, like: Tensor) -> Tensor:
        if isinstance(types, int):
            out = torch.full(like.shape[:-1], types, dtype=torch.long, device=like.device)
        else:
            out = types.to(device=like.device, dtype=torch.long)
        if bool(((out < 0) | (out >= self.num_types)).any()):
            raise IndexError("type index is outside the Lean* class table")
        return out

    def child_down(
        self,
        x: Tensor,
        t_in: Tensor | int = 0,
        t_out: Tensor | int = 0,
    ) -> Tensor:
        """Typed parent-to-first-child map D(t_i, t_o). x is (..., d)."""
        tin = self._types(t_in, x)
        tout = self._types(t_out, x)
        w = self.weight_d(tin.reshape(-1), tout.reshape(-1)).reshape(*x.shape[:-1], self.dim, self.dim)
        z = torch.matmul(w, x.unsqueeze(-1)).squeeze(-1) + self.b
        return self._activate(z)

    def child_up(
        self,
        y: Tensor,
        t_in: Tensor | int = 0,
        t_out: Tensor | int = 0,
    ) -> Tensor:
        """Inverse of the typed parent-to-first-child map."""
        tin = self._types(t_in, y)
        tout = self._types(t_out, y)
        w = self.weight_d(tin.reshape(-1), tout.reshape(-1)).reshape(*y.shape[:-1], self.dim, self.dim)
        pre = self._activate_inverse(y) - self.b
        # W is orthogonal, so W^{-1} = W^T.
        return torch.matmul(w.transpose(-1, -2), pre.unsqueeze(-1)).squeeze(-1)

    def sibling_down(
        self,
        x: Tensor,
        t_in: Tensor | int = 0,
        t_out: Tensor | int = 0,
    ) -> Tensor:
        """Typed child-to-right-sibling map S(t_i, t_o). x is (..., d)."""
        tin = self._types(t_in, x)
        tout = self._types(t_out, x)
        w = self.weight_s(tin.reshape(-1), tout.reshape(-1)).reshape(*x.shape[:-1], self.dim, self.dim)
        return torch.matmul(w, x.unsqueeze(-1)).squeeze(-1) + self.sibling_bias_vector()

    def sibling_up(
        self,
        y: Tensor,
        t_in: Tensor | int = 0,
        t_out: Tensor | int = 0,
    ) -> Tensor:
        """Inverse of the typed child-to-right-sibling map."""
        tin = self._types(t_in, y)
        tout = self._types(t_out, y)
        w = self.weight_s(tin.reshape(-1), tout.reshape(-1)).reshape(*y.shape[:-1], self.dim, self.dim)
        pre = y - self.sibling_bias_vector()
        return torch.matmul(w.transpose(-1, -2), pre.unsqueeze(-1)).squeeze(-1)

    def down(self, child: int, x: Tensor) -> Tensor:
        """Untyped fallback used when endpoint types are not supplied.

        Applies the first-child map with both types 0, then `child` sibling
        maps with both types 0. x is (..., d). child may be any index >= 0.
        """
        self._check_child(child)
        y = self.child_down(x, 0, 0)
        for _ in range(child):
            y = self.sibling_down(y, 0, 0)
        return y

    def up(self, child: int, y: Tensor) -> Tensor:
        """Inverse of down(child, ·) with both endpoint types 0."""
        self._check_child(child)
        x = y
        for _ in range(child):
            x = self.sibling_up(x, 0, 0)
        return self.child_up(x, 0, 0)

    def _check_child(self, child: int) -> None:
        if child < 0:
            raise IndexError(f"child index {child} is negative")

    def _left_sibling(self, parent: Tensor, child_index: Tensor, mask: Tensor) -> Tensor:
        """Index of the left sibling, or -1. Shape (B, N)."""
        bsz, n = parent.shape
        left = parent.new_full((bsz, n), -1)
        for b in range(bsz):
            slot: dict[tuple[int, int], int] = {}
            for node in range(n):
                if not bool(mask[b, node]):
                    continue
                p = int(parent[b, node])
                c = int(child_index[b, node])
                if p >= 0 and c >= 0:
                    slot[(p, c)] = node
            for node in range(n):
                if not bool(mask[b, node]):
                    continue
                p = int(parent[b, node])
                c = int(child_index[b, node])
                if p >= 0 and c > 0:
                    prev = slot.get((p, c - 1))
                    if prev is None:
                        raise ValueError("a sibling has no left sibling")
                    left[b, node] = prev
        return left

    def absolute(
        self,
        parent: Tensor,
        child_index: Tensor,
        mask: Tensor,
        type_ids: Tensor | None = None,
    ) -> Tensor:
        """Absolute tree positional embedding for every node.

        parent, child_index, mask: (B, N). parent[b, n] is the parent index
        within the same tree, or -1 for the root. child_index[b, n] is which
        child of that parent the node is, or -1 for the root. mask is True
        on real nodes. type_ids is (B, N) Lean* class indices. If omitted,
        every node has type 0.

        The first child applies typed D to its parent. A later child applies
        typed S to its left sibling. Returns (B, N, d). Padded positions are zero.
        """
        if parent.shape != child_index.shape or parent.shape != mask.shape:
            raise ValueError("parent, child_index, and mask must share shape (B, N)")
        bsz, n = parent.shape
        device = self.root.device
        pos = self.root.new_zeros(bsz, n, self.dim)
        parent = parent.to(device)
        child_index = child_index.to(device)
        mask = mask.to(device=device, dtype=torch.bool)
        if type_ids is None:
            types = torch.zeros(bsz, n, dtype=torch.long, device=device)
        else:
            if type_ids.shape != parent.shape:
                raise ValueError("type_ids must share shape (B, N)")
            types = type_ids.to(device=device, dtype=torch.long)

        is_root = mask & (parent < 0)
        pos = torch.where(is_root.unsqueeze(-1), self.root.view(1, 1, self.dim), pos)
        left = self._left_sibling(parent, child_index, mask)

        ready = is_root.clone()
        for _ in range(n):
            pending = mask & ~ready
            if not bool(pending.any()):
                break
            source_ready = torch.zeros_like(pending)
            first = pending & (parent >= 0) & (child_index == 0)
            if bool(first.any()):
                b_idx, n_idx = first.nonzero(as_tuple=True)
                source_ready[b_idx, n_idx] = ready[b_idx, parent[b_idx, n_idx]]
            later = pending & (parent >= 0) & (child_index > 0)
            if bool(later.any()):
                b_idx, n_idx = later.nonzero(as_tuple=True)
                source_ready[b_idx, n_idx] = ready[b_idx, left[b_idx, n_idx]]
            step = pending & source_ready
            if not bool(step.any()):
                raise ValueError("tree is disconnected, cyclic, or a parent index is invalid")
            b_idx, n_idx = step.nonzero(as_tuple=True)
            c_idx = child_index[b_idx, n_idx]
            out = pos.new_empty(b_idx.shape[0], self.dim)
            is_first = c_idx == 0
            if bool(is_first.any()):
                src = parent[b_idx[is_first], n_idx[is_first]]
                bb = b_idx[is_first]
                out[is_first] = self.child_down(
                    pos[bb, src],
                    types[bb, src],
                    types[bb, n_idx[is_first]],
                )
            is_later = c_idx > 0
            if bool(is_later.any()):
                src = left[b_idx[is_later], n_idx[is_later]]
                bb = b_idx[is_later]
                out[is_later] = self.sibling_down(
                    pos[bb, src],
                    types[bb, src],
                    types[bb, n_idx[is_later]],
                )
            if bool((c_idx < 0).any()):
                raise IndexError("a non-root node has a negative child index")
            pos[b_idx, n_idx] = out
            ready[b_idx, n_idx] = True
        if bool((mask & ~ready).any()):
            raise ValueError("could not assign every node a positional embedding")
        return pos

    def regularization(self) -> Tensor:
        """Soft penalty on the input-type and output-type factors."""
        terms = (self.I_d, self.O_d, self.I_s, self.O_s)
        return 0.5 * sum(t.pow(2).mean() for t in terms) / len(terms)

    def _to_parent(
        self,
        parent_row: Tensor,
        child_row: Tensor,
        type_row: Tensor | None,
        node: int,
        y: Tensor,
    ) -> Tensor:
        """Undo the edges from `node` back to its parent."""
        p = int(parent_row[node])
        if p < 0:
            raise ValueError("root has no parent")
        chain = [node]
        cur = node
        while int(child_row[cur]) > 0:
            left = self._left_of(parent_row, child_row, cur)
            chain.append(left)
            cur = left
        # chain is node, left sibling, ..., first child.
        for i in range(len(chain) - 1):
            right = chain[i]
            left_node = chain[i + 1]
            tin, tout = self._pair(type_row, left_node, right)
            y = self.sibling_up(y, tin, tout)
        first = chain[-1]
        tin, tout = self._pair(type_row, p, first)
        return self.child_up(y, tin, tout)

    def _from_parent(
        self,
        parent_row: Tensor,
        child_row: Tensor,
        type_row: Tensor | None,
        node: int,
        y: Tensor,
    ) -> Tensor:
        """Apply the edges from the parent of `node` down to `node`."""
        p = int(parent_row[node])
        if p < 0:
            raise ValueError("root has no parent")
        chain = [node]
        cur = node
        while int(child_row[cur]) > 0:
            left = self._left_of(parent_row, child_row, cur)
            chain.append(left)
            cur = left
        chain = list(reversed(chain))
        first = chain[0]
        tin, tout = self._pair(type_row, p, first)
        y = self.child_down(y, tin, tout)
        for i in range(len(chain) - 1):
            left_node = chain[i]
            right = chain[i + 1]
            tin, tout = self._pair(type_row, left_node, right)
            y = self.sibling_down(y, tin, tout)
        return y

    def _left_of(self, parent_row: Tensor, child_row: Tensor, node: int) -> int:
        p = int(parent_row[node])
        want = int(child_row[node]) - 1
        for other in range(parent_row.shape[0]):
            if int(parent_row[other]) == p and int(child_row[other]) == want:
                return other
        raise ValueError("a sibling has no left sibling")

    def _pair(self, type_row: Tensor | None, src: int, dst: int) -> tuple[int, int]:
        if type_row is None:
            return 0, 0
        return int(type_row[src]), int(type_row[dst])

    def relative_path_embedding(
        self,
        parent_row: Tensor,
        child_row: Tensor,
        source: int,
        target: int,
        type_row: Tensor | None = None,
    ) -> Tensor:
        """Apply the typed UD path from source to target to the root embedding.

        Going up from a node to its parent undoes the sibling chain back to
        the first child, then undoes D. Going down applies D to the first
        child, then S along the sibling chain to the target node.
        """
        up_nodes, down_nodes = ud_path(parent_row, child_row, source, target)
        y = self.root
        for node in up_nodes:
            y = self._to_parent(parent_row, child_row, type_row, node, y)
        for node in down_nodes:
            y = self._from_parent(parent_row, child_row, type_row, node, y)
        return y


def ud_path(
    parent_row: Tensor,
    child_row: Tensor,
    source: int,
    target: int,
) -> tuple[list[int], list[int]]:
    """Nodes left while going up from source, and nodes entered while going down to target.

    Each listed node carries the child index of the edge used.
    """
    def ancestors(node: int) -> list[int]:
        chain = [node]
        seen = {node}
        while int(parent_row[node]) >= 0:
            node = int(parent_row[node])
            if node in seen:
                raise ValueError("cycle in parent pointers")
            seen.add(node)
            chain.append(node)
        return chain

    src_anc = ancestors(source)
    tgt_anc = ancestors(target)
    src_set = set(src_anc)
    lca = None
    for node in tgt_anc:
        if node in src_set:
            lca = node
            break
    if lca is None:
        raise ValueError("nodes do not share a root")

    up_nodes = []
    node = source
    while node != lca:
        up_nodes.append(node)
        node = int(parent_row[node])

    down_rev = []
    node = target
    while node != lca:
        down_rev.append(node)
        node = int(parent_row[node])
    down_nodes = list(reversed(down_rev))
    return up_nodes, down_nodes
