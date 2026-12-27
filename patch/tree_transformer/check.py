"""Check U[i](D[i](x)) = x and run one classifier step on random trees."""

from __future__ import annotations

import copy
from pathlib import Path

import torch
from torch import Tensor

from .embed import TreePositionEmbedding
from .model import TreeTransformerClassifier, TreeTransformerConfig
from .sections import LEMMA_SECTIONS, lemma_sections


def random_forest(
    batch: int,
    max_nodes: int,
    max_children: int,
    feat: int,
    generator: torch.Generator,
) -> tuple[Tensor, Tensor, Tensor, Tensor]:
    parent = torch.full((batch, max_nodes), -1, dtype=torch.long)
    child = torch.full((batch, max_nodes), -1, dtype=torch.long)
    mask = torch.zeros(batch, max_nodes, dtype=torch.bool)
    features = torch.randn(batch, max_nodes, feat, generator=generator)
    for b in range(batch):
        n = int(torch.randint(2, max_nodes + 1, (1,), generator=generator))
        mask[b, :n] = True
        used = [0] * n
        for node in range(1, n):
            # Prefer a parent that still has a free child slot.
            choices = [p for p in range(node) if used[p] < max_children]
            p = choices[int(torch.randint(0, len(choices), (1,), generator=generator))]
            parent[b, node] = p
            child[b, node] = used[p]
            used[p] += 1
    return features, parent, child, mask


def identity_error(emb: TreePositionEmbedding, samples: int = 16) -> float:
    # float64 checks the identity itself; float32 drift grows with the sibling index.
    emb = copy.deepcopy(emb).double()
    x = torch.randn(samples, emb.dim, dtype=torch.float64)
    worst = 0.0
    for i in range(emb.max_children + 8):
        y = emb.down(i, x)
        back = emb.up(i, y)
        worst = max(worst, float((back - x).abs().max()))
        # The other direction, U then D, should also recover y.
        fwd = emb.down(i, emb.up(i, y))
        worst = max(worst, float((fwd - y).abs().max()))
    return worst


def main() -> None:
    torch.manual_seed(0)
    gen = torch.Generator().manual_seed(0)
    for activation in (None, "leaky_relu"):
        emb = TreePositionEmbedding(dim=8, max_children=4, eps=1e-3, activation=activation)
        err = identity_error(emb)
        print(f"identity activation={activation!r} max_abs_error={err:.3e}")
        if err > 1e-4:
            raise SystemExit("identity failed")

        # Gradient through the inverse reaches the type factors and the bias.
        emb.zero_grad()
        x = torch.randn(5, emb.dim)
        y = emb.down(1, x)
        loss = emb.up(1, y).pow(2).mean()
        loss.backward()
        if emb.I_d.grad is None or emb.b.grad is None:
            raise SystemExit("inverse did not pass gradient to I_d or b")
        if float(emb.I_d.grad.abs().sum()) == 0:
            raise SystemExit("I_d gradient through the inverse is zero")
        print(f"inverse gradient activation={activation!r} ok")

    sections = lemma_sections(Path(__file__).resolve().parents[2] / "Lemma")
    assert len(sections) == 25 and tuple(sections) == LEMMA_SECTIONS
    legacy = TreeTransformerConfig(id2label={"0": "Nat", "1": "AbsoluteValue"})
    assert legacy.label2id == {"Nat": 0, "AbsoluteValue": 1}
    assert legacy.num_classes == legacy.num_labels == 2
    assert TreeTransformerConfig(num_classes=3).num_labels == 3
    features, parent, child, mask = random_forest(4, 12, 4, feat=6, generator=gen)
    model = TreeTransformerClassifier(
        in_features=6,
        d_model=16,
        pos_dim=16,
        max_children=4,
        nhead=4,
        num_layers=2,
        dropout=0.0,
    )
    logits = model(features=features, parent=parent, child_index=child, mask=mask).logits
    assert logits.shape == (features.shape[0], len(sections))
    assert model.config.id2label == dict(enumerate(sections))
    assert model.config.label2id == {name: i for i, name in enumerate(sections)}
    labels = torch.randint(0, len(sections), (features.shape[0],), generator=gen)
    loss = torch.nn.functional.cross_entropy(logits, labels)
    loss = loss + model.auxiliary_loss(parent, child, mask)
    loss.backward()
    print(f"classifier logits={tuple(logits.shape)} loss={float(loss):.4f}")
    if not bool(torch.isfinite(logits).all()):
        raise SystemExit("classifier logits are not finite")
    model.eval()
    with torch.no_grad():
        eval_logits = model(features=features, parent=parent, child_index=child, mask=mask).logits
    print(f"classifier eval finite={bool(torch.isfinite(eval_logits).all())}")
    if not bool(torch.isfinite(eval_logits).all()):
        raise SystemExit("classifier eval logits are not finite")
    # Identity still holds after construction; parameters are unchanged by backward.
    err = identity_error(model.tree_pos)
    print(f"identity after backward max_abs_error={err:.3e}")
    if err > 1e-4:
        raise SystemExit("identity failed after backward")

    # Deeper path: go down two edges and back up.
    emb = TreePositionEmbedding(dim=8, max_children=3, activation="leaky_relu")
    emb = copy.deepcopy(emb).double()
    x = emb.root
    y = emb.down(2, emb.down(0, x))
    back = emb.up(0, emb.up(2, y))
    path_err = float((back - x).abs().max())
    print(f"two-step round trip max_abs_error={path_err:.3e}")
    if path_err > 1e-4:
        raise SystemExit("path inverse failed")
    # A child index past the old max_children cap must still invert.
    emb = TreePositionEmbedding(dim=8, max_children=2, eps=1e-3)
    emb = emb.double()
    x = torch.randn(6, emb.dim, dtype=torch.float64)
    far = 17
    err = float((emb.up(far, emb.down(far, x)) - x).abs().max())
    print(f"identity past old sibling cap child={far} max_abs_error={err:.3e}")
    if err > 1e-4:
        raise SystemExit("identity failed past the old sibling cap")
    gap = float((emb.down(1, x) - emb.down(0, x)).abs().max())
    print(f"D[1] differs from D[0] max_abs_gap={gap:.3e}")
    if gap == 0:
        raise SystemExit("D[1] equals D[0]")
    typed_checks()
    print("ok")


def typed_checks() -> None:
    from .input_layer import flatten_tree
    from .lean_types import CLASS_INDEX, NUM_TYPES, type_of_head

    if NUM_TYPES != 231 or len(CLASS_INDEX) != NUM_TYPES:
        raise SystemExit(f"expected 231 distinct Lean* constructors, got {len(CLASS_INDEX)}")
    if type_of_head("LeanColon") != CLASS_INDEX["LeanColon"]:
        raise SystemExit("LeanColon type mismatch")
    if type_of_head("LeanAdd2") != CLASS_INDEX["LeanAdd"]:
        raise SystemExit("decorated constructor was not mapped to its class")
    if type_of_head("foo") != CLASS_INDEX["LeanToken"]:
        raise SystemExit("leaf text was not mapped to LeanToken")

    emb = TreePositionEmbedding(dim=8, max_children=4, eps=1e-3).double()
    x = torch.randn(6, emb.dim, dtype=torch.float64)
    pairs = [(0, 1), (3, 7), (10, 10), (40, 2)]
    worst = 0.0
    for tin, tout in pairs:
        y = emb.child_down(x, tin, tout)
        back = emb.child_up(y, tin, tout)
        worst = max(worst, float((back - x).abs().max()))
        y = emb.sibling_down(x, tin, tout)
        back = emb.sibling_up(y, tin, tout)
        worst = max(worst, float((back - x).abs().max()))
        w = emb.weight_d(
            torch.tensor([tin]), torch.tensor([tout])
        )[0]
        eye = torch.eye(emb.dim, dtype=torch.float64)
        worst = max(worst, float((w.T @ w - eye).abs().max()))
    print(f"typed inverse and orthogonality max_abs_error={worst:.3e}")
    if worst > 1e-4:
        raise SystemExit("typed inverse failed")

    same_in = emb.child_down(x, 1, 2)
    other_out = emb.child_down(x, 1, 3)
    other_in = emb.child_down(x, 4, 2)
    gap_out = float((same_in - other_out).abs().max())
    gap_in = float((same_in - other_in).abs().max())
    print(f"D depends on output type gap={gap_out:.3e} and input type gap={gap_in:.3e}")
    if gap_out == 0 or gap_in == 0:
        raise SystemExit("D does not depend on both endpoint types")
    s_gap_out = float((emb.sibling_down(x, 1, 2) - emb.sibling_down(x, 1, 3)).abs().max())
    s_gap_in = float((emb.sibling_down(x, 1, 2) - emb.sibling_down(x, 4, 2)).abs().max())
    print(f"S depends on output type gap={s_gap_out:.3e} and input type gap={s_gap_in:.3e}")
    if s_gap_out == 0 or s_gap_in == 0:
        raise SystemExit("S does not depend on both endpoint types")

    # parent
    #   first child LeanAdd
    #     ...
    #   second child
    tree = {
        "head": "LeanColon",
        "args": [
            {"head": "LeanAdd", "args": [{"head": "x", "args": []}]},
            {"head": "LeanMul", "args": []},
            {"head": "y", "args": []},
        ],
    }
    heads, parents, children = flatten_tree(tree)
    types = torch.tensor([[type_of_head(h) for h in heads]])
    parent = torch.tensor([parents])
    child = torch.tensor([children])
    mask = torch.ones(1, len(heads), dtype=torch.bool)
    pos = emb.absolute(parent, child, mask, types)
    # node 1 is first child of root: D(root type, node type)
    expect_first = emb.child_down(pos[0, 0], int(types[0, 0]), int(types[0, 1]))
    err_first = float((pos[0, 1] - expect_first).abs().max())
    # node index: 0 root, 1 LeanAdd, 2 x, 3 LeanMul, 4 y
    expect_second = emb.sibling_down(pos[0, 1], int(types[0, 1]), int(types[0, 3]))
    err_second = float((pos[0, 3] - expect_second).abs().max())
    expect_third = emb.sibling_down(pos[0, 3], int(types[0, 3]), int(types[0, 4]))
    err_third = float((pos[0, 4] - expect_third).abs().max())
    print(
        f"first-child edge error={err_first:.3e} "
        f"right-sibling edges error={err_second:.3e},{err_third:.3e}"
    )
    if max(err_first, err_second, err_third) > 1e-4:
        raise SystemExit("absolute embedding did not follow the typed edges")

    # Round trip from the third child back to the root along the sibling chain.
    back = emb.sibling_up(pos[0, 4], int(types[0, 3]), int(types[0, 4]))
    back = emb.sibling_up(back, int(types[0, 1]), int(types[0, 3]))
    back = emb.child_up(back, int(types[0, 0]), int(types[0, 1]))
    err_back = float((back - pos[0, 0]).abs().max())
    print(f"typed path back to parent max_abs_error={err_back:.3e}")
    if err_back > 1e-4:
        raise SystemExit("typed path inverse failed")


if __name__ == "__main__":
    main()
