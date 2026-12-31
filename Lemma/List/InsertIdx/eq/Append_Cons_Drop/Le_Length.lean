module
public import Initialize.Tactic.Attr.Basic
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
  (h₀ : i ≤ l.length) :
-- imply
  l.insertIdx i w = l.take i ++ w :: l.drop i :=
-- proof
  GLnBuilding.insertIdx_eq_take_append_drop' h₀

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
  (h₁ : l.Pairwise R)
  (h₀ : i ≤ l.length)
  (h₂ : ∀ x ∈ l.take i, R x w)
  (h₃ : ∀ y ∈ l.drop i, R w y) :
-- imply
  (l.insertIdx i w).Pairwise R :=
-- proof
  GLnBuilding.pairwise_insertIdx_of_pairwise h₁ h₀ h₂ h₃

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
  (h₄ : l.IsChain R)
  (h₀ : i ≤ l.length)
  (h₂ : ∀ x ∈ l.take i, R x w)
  (h₃ : ∀ y ∈ l.drop i, R w y) :
-- imply
  (l.insertIdx i w).IsChain R :=
-- proof
  GLnBuilding.isChain_insertIdx_of_isChain h₄ h₀ h₂ h₃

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
  (h₅ : a ≠ b)
  (h₀ : i ≤ l.length) :
-- imply
  l.insertIdx i a ≠ l.insertIdx i b :=
-- proof
  GLnBuilding.insertIdx_ne_of_ne h₅ h₀


lemma insertIdx_eq_take_append_drop'_eq
  {α : Type*}
  {l : List α}
  {w : α}
  {i : ℕ}
-- given
  (h₀ : i ≤ l.length) :
-- imply
  l.insertIdx i w = l.take i ++ w :: l.drop i :=
-- proof
  main h₀


lemma pairwise_insertIdx_of_pairwise_eq
  {α : Type*}
  {R : α → α → Prop}
  {l : List α}
  {w : α}
  {i : ℕ}
-- given
  (h₁ : l.Pairwise R)
  (h₀ : i ≤ l.length)
  (h₂ : ∀ x ∈ l.take i, R x w)
  (h₃ : ∀ y ∈ l.drop i, R w y) :
-- imply
  (l.insertIdx i w).Pairwise R :=
-- proof
  pairwise_insertIdx_of_pairwise_eq_aux h₁ h₀ h₂ h₃


lemma isChain_insertIdx_of_isChain_eq
  {α : Type*}
  {R : α → α → Prop}
  [Trans R R R]
  {l : List α}
  {w : α}
  {i : ℕ}
-- given
  (h₄ : l.IsChain R)
  (h₀ : i ≤ l.length)
  (h₂ : ∀ x ∈ l.take i, R x w)
  (h₃ : ∀ y ∈ l.drop i, R w y) :
-- imply
  (l.insertIdx i w).IsChain R :=
-- proof
  isChain_insertIdx_of_isChain_eq_aux h₄ h₀ h₂ h₃


lemma insertIdx_ne_of_ne_eq
  {α : Type*}
  {l : List α}
  {a b : α}
  {i : ℕ}
-- given
  (h₅ : a ≠ b)
  (h₀ : i ≤ l.length) :
-- imply
  l.insertIdx i a ≠ l.insertIdx i b :=
-- proof
  insertIdx_ne_of_ne_eq_aux h₅ h₀


-- created on 2026-10-23
-- updated on 2026-12-31
