module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SimpleGraph.SaturatingNonedge
open Finset SimpleGraph


/--
[isSaturatingNonedge_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/SaturatingNonedge.lean)
-/
@[path]
private lemma main
  {F : SimpleGraph V}
  {G : SimpleGraph W}
  {x y : W} :
-- imply
  IsSaturatingNonedge F G x y ↔
      x ≠ y ∧ ¬G.Adj x y ∧ IsContained F (G ⊔ edge x y) :=
-- proof
  Iff.rfl

/--
[IsSaturatingNonedge.symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/SaturatingNonedge.lean)
-/
@[path]
private lemma isSaturatingNonedge_symm
  {F : SimpleGraph V}
  {G : SimpleGraph W}
  {x y : W}
-- given
  (h : IsSaturatingNonedge F G x y) :
-- imply
  IsSaturatingNonedge F G y x := by
-- proof
  refine ⟨Ne.symm h.1, fun hadj => h.2.1 (G.adj_symm hadj), ?_⟩
  simpa only [edge_comm y x] using h.2.2

/--
[IsSaturatingNonedge.ne](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/SaturatingNonedge.lean)
-/
@[path]
private lemma ne
  {F : SimpleGraph V}
  {G : SimpleGraph W}
  {x y : W}
-- given
  (h : IsSaturatingNonedge F G x y) :
-- imply
  x ≠ y :=
-- proof
  h.1

/--
[IsSaturatingNonedge.not_adj](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/SaturatingNonedge.lean)
-/
@[path]
private lemma not_adj
  {F : SimpleGraph V}
  {G : SimpleGraph W}
  {x y : W}
-- given
  (h : IsSaturatingNonedge F G x y) :
-- imply
  ¬G.Adj x y :=
-- proof
  h.2.1

/--
[IsSaturatingNonedge.newCopy_of_free](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/SaturatingNonedge.lean)
-/
@[path]
private lemma newCopy_of_free
  {F : SimpleGraph V}
  {G : SimpleGraph W}
  {x y : W}
-- given
  (h : IsSaturatingNonedge F G x y)
  (h₀ : Free F G) :
-- imply
  IsContained F (G ⊔ edge x y) ∧ ¬IsContained F G :=
-- proof
  ⟨h.2.2, h₀⟩

/--
[saturatingNonedgeGraph_adj](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/SaturatingNonedge.lean)
-/
@[path]
private lemma saturatingNonedgeGraph_adj
  {F : SimpleGraph V}
  {G : SimpleGraph W}
  {x y : W} :
-- imply
  (saturatingNonedgeGraph F G).Adj x y ↔ IsSaturatingNonedge F G x y := by
-- proof
  simp only [saturatingNonedgeGraph, fromRel_adj]
  constructor
  ·
    rintro ⟨_, h | h⟩
    · exact h
    · exact isSaturatingNonedge_symm h
  ·
    intro h
    exact ⟨ne h, Or.inl h⟩

/--
[numSaturatingNonedges_eq_card_edgeFinset](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/SaturatingNonedge.lean)
-/
@[path]
private lemma numSaturatingNonedges_eq_card_edgeFinset
  {F : SimpleGraph V}
  {G : SimpleGraph W} [Fintype (saturatingNonedgeGraph F G).edgeSet] :
-- imply
  numSaturatingNonedges F G = #(saturatingNonedgeGraph F G).edgeFinset :=
-- proof
  rfl

public abbrev SimpleGraph.isSaturatingNonedge_iff :=
  @SimpleGraph.SaturatingNonedge

public abbrev SimpleGraph.IsSaturatingNonedge.symm :=
  @SimpleGraph.SaturatingNonedge.isSaturatingNonedge_symm

public abbrev SimpleGraph.IsSaturatingNonedge.ne :=
  @SimpleGraph.SaturatingNonedge.ne

public abbrev SimpleGraph.IsSaturatingNonedge.not_adj :=
  @SimpleGraph.SaturatingNonedge.not_adj

public abbrev SimpleGraph.IsSaturatingNonedge.newCopy_of_free
  (F : SimpleGraph V)
  (G : SimpleGraph W)
  {x y : W}
  (h : IsSaturatingNonedge F G x y)
  (h₁ : Free F G) :
  IsContained F (G ⊔ edge x y) ∧ ¬IsContained F G :=
  SimpleGraph.SaturatingNonedge.newCopy_of_free h h₁

public abbrev SimpleGraph.saturatingNonedgeGraph_adj :=
  @SimpleGraph.SaturatingNonedge.saturatingNonedgeGraph_adj

public abbrev SimpleGraph.numSaturatingNonedges_eq_card_edgeFinset :=
  @SimpleGraph.SaturatingNonedge.numSaturatingNonedges_eq_card_edgeFinset


-- created on 2026-10-20
-- updated on 2026-12-13
