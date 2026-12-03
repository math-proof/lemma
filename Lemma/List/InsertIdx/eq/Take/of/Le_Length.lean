module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.Buildings.code.SphericalBuilding.GLnGapAnalysis
public import Theorem.v1.Atlas.Buildings.code.SphericalBuilding.GLnGapAnalysis.Part2
public section


/--
[insertIdx_eq_take_append_drop'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/GLnGapAnalysis.lean)
-/
@[path]
private lemma main
  {α : Type*}
  {l : List α}
  {w : α}
  {i : ℕ}
-- given
  (hi : i ≤ l.length) :
-- imply
  l.insertIdx i w = l.take i ++ w :: l.drop i :=
-- proof
  GLnBuilding.insertIdx_eq_take_append_drop' hi

/--
[pairwise_insertIdx_of_pairwise](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/GLnGapAnalysis.lean)
-/
@[path]
private lemma pairwise_insertIdx_of_pairwise_eq_aux
  {α : Type*}
  {R : α → α → Prop}
  {l : List α}
  {w : α}
  {i : ℕ}
-- given
  (hpw : l.Pairwise R)
  (hi : i ≤ l.length)
  (hbefore : ∀ x ∈ l.take i, R x w)
  (hafter : ∀ y ∈ l.drop i, R w y) :
-- imply
  (l.insertIdx i w).Pairwise R :=
-- proof
  GLnBuilding.pairwise_insertIdx_of_pairwise hpw hi hbefore hafter

/--
[isChain_insertIdx_of_isChain](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/GLnGapAnalysis.lean)
-/
@[path]
private lemma isChain_insertIdx_of_isChain_eq_aux
  {α : Type*}
  {R : α → α → Prop}
  [Trans R R R]
  {l : List α}
  {w : α}
  {i : ℕ}
-- given
  (hch : l.IsChain R)
  (hi : i ≤ l.length)
  (hbefore : ∀ x ∈ l.take i, R x w)
  (hafter : ∀ y ∈ l.drop i, R w y) :
-- imply
  (l.insertIdx i w).IsChain R :=
-- proof
  GLnBuilding.isChain_insertIdx_of_isChain hch hi hbefore hafter

/--
[insertIdx_ne_of_ne](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/GLnGapAnalysis.lean)
-/
@[path]
private lemma insertIdx_ne_of_ne_eq_aux
  {α : Type*}
  {l : List α}
  {a b : α}
  {i : ℕ}
-- given
  (hne : a ≠ b)
  (hi : i ≤ l.length) :
-- imply
  l.insertIdx i a ≠ l.insertIdx i b :=
-- proof
  GLnBuilding.insertIdx_ne_of_ne hne hi


lemma insertIdx_eq_take_append_drop'_eq
  {α : Type*}
  {l : List α}
  {w : α}
  {i : ℕ}
-- given
  (hi : i ≤ l.length) :
-- imply
  l.insertIdx i w = l.take i ++ w :: l.drop i :=
-- proof
  main hi


lemma pairwise_insertIdx_of_pairwise_eq
  {α : Type*}
  {R : α → α → Prop}
  {l : List α}
  {w : α}
  {i : ℕ}
-- given
  (hpw : l.Pairwise R)
  (hi : i ≤ l.length)
  (hbefore : ∀ x ∈ l.take i, R x w)
  (hafter : ∀ y ∈ l.drop i, R w y) :
-- imply
  (l.insertIdx i w).Pairwise R :=
-- proof
  pairwise_insertIdx_of_pairwise_eq_aux hpw hi hbefore hafter


lemma isChain_insertIdx_of_isChain_eq
  {α : Type*}
  {R : α → α → Prop}
  [Trans R R R]
  {l : List α}
  {w : α}
  {i : ℕ}
-- given
  (hch : l.IsChain R)
  (hi : i ≤ l.length)
  (hbefore : ∀ x ∈ l.take i, R x w)
  (hafter : ∀ y ∈ l.drop i, R w y) :
-- imply
  (l.insertIdx i w).IsChain R :=
-- proof
  isChain_insertIdx_of_isChain_eq_aux hch hi hbefore hafter


lemma insertIdx_ne_of_ne_eq
  {α : Type*}
  {l : List α}
  {a b : α}
  {i : ℕ}
-- given
  (hne : a ≠ b)
  (hi : i ≤ l.length) :
-- imply
  l.insertIdx i a ≠ l.insertIdx i b :=
-- proof
  insertIdx_ne_of_ne_eq_aux hne hi


-- created on 2026-10-23
