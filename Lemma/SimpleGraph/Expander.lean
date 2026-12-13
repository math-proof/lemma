module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SimpleGraph.Expander
open SimpleGraph


/--
[mem_externalNeighborSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Expander.lean)
-/
@[path]
private lemma main
  {G : SimpleGraph V}
  {A : Set V}
  {v : V} :
-- imply
  v ∈ G.externalNeighborSet A ↔ v ∉ A ∧ ∃ a ∈ A, G.Adj a v :=
-- proof
  Iff.rfl

/--
[externalNeighborSet_disjoint](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Expander.lean)
-/
@[path]
private lemma externalNeighborSet_disjoint
  {G : SimpleGraph V}
  {A : Set V} :
-- imply
  Disjoint (G.externalNeighborSet A) A := by
-- proof
  rw [Set.disjoint_left]
  intro v hv hA
  exact hv.1 hA

/--
[exists_adj_of_mem_externalNeighborSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Expander.lean)
-/
@[path]
private lemma exists_adj_of_mem_externalNeighborSet
  {G : SimpleGraph V}
  {A : Set V}
  {v : V}
-- given
  (h : v ∈ G.externalNeighborSet A) :
-- imply
  ∃ a ∈ A, G.Adj a v :=
-- proof
  h.2

/--
[IsCExpander.pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Expander.lean)
-/
@[path]
private lemma isCExpander_pos
  [Finite V]
  {G : SimpleGraph V}
  {C : ℝ}
-- given
  (h : G.IsCExpander C) :
-- imply
  C > 0 :=
-- proof
  h.1

/--
[IsCExpander.small_expansion](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Expander.lean)
-/
@[path]
private lemma isCExpander_small_expansion
  [Finite V]
  {G : SimpleGraph V}
  {C : ℝ}
  {A : Set V}
-- given
  (h : G.IsCExpander C)
  (hA : (A.ncard : ℝ) < (Nat.card V : ℝ) / (2 * C)) :
-- imply
  C * (A.ncard : ℝ) ≤ ((G.externalNeighborSet A).ncard : ℝ) :=
-- proof
  h.2.1 A hA

/--
[IsCExpander.large_edge](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Expander.lean)
-/
@[path]
private lemma isCExpander_large_edge
  [Finite V]
  {G : SimpleGraph V}
  {C : ℝ}
  {A B : Set V}
-- given
  (h : G.IsCExpander C)
  (hdis : Disjoint A B)
  (hA : (Nat.card V : ℝ) / (2 * C) ≤ (A.ncard : ℝ))
  (hB : (Nat.card V : ℝ) / (2 * C) ≤ (B.ncard : ℝ)) :
-- imply
  ∃ a ∈ A, ∃ b ∈ B, G.Adj a b :=
-- proof
  h.2.2 A B hdis hA hB

/--
[IsUniformVertexExpander.pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Expander.lean)
-/
@[path]
private lemma isUniformVertexExpander_pos
  [Finite V]
  {G : SimpleGraph V}
  {h : ℝ}
-- given
  (h' : G.IsUniformVertexExpander h) :
-- imply
  h > 0 :=
-- proof
  h'.1

/--
[IsUniformVertexExpander.small_expansion](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Expander.lean)
-/
@[path]
private lemma isUniformVertexExpander_small_expansion
  [Finite V]
  {G : SimpleGraph V}
  {h : ℝ}
  {S : Set V}
-- given
  (h' : G.IsUniformVertexExpander h)
  (hS : (S.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2) :
-- imply
  h * (S.ncard : ℝ) ≤ ((G.externalNeighborSet S).ncard : ℝ) :=
-- proof
  h'.2 S hS


-- created on 2026-10-20
-- updated on 2026-12-13
