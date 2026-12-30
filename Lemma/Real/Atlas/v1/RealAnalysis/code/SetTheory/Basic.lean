module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Set
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[de_morgan_laws](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/SetTheory/Basic.lean)
-/
@[path]
private lemma main
  {A B C : Set α} :
-- imply
  (B ∪ C)ᶜ = Bᶜ ∩ Cᶜ ∧ (B ∩ C)ᶜ = Bᶜ ∪ Cᶜ ∧ A \ (B ∪ C) = (A \ B) ∩ (A \ C) ∧ A \ (B ∩ C) = (A \ B) ∪ (A \ C) :=
-- proof
  ⟨compl_union B C, compl_inter B C, diff_inter_diff.symm, Set.diff_inter⟩


/--
[de_morgan_laws](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/SetTheory/Basic.lean)
-/
public abbrev SetTheory.de_morgan_laws := @_root_.main



/--
[well_ordering_nat](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/SetTheory/Basic.lean)
-/
@[path]
private lemma well_ordering_nat_path
  {A B C : Set α}
  {S : Set ℕ}
-- given
  (hS : S.Nonempty) :
-- imply
  ∃ x ∈ S, ∀ y ∈ S, x ≤ y := by
-- proof
  classical
  have ⟨n, hn⟩ := hS
  exact ⟨Nat.find ⟨n, hn⟩, Nat.find_spec ⟨n, hn⟩, fun y hy => Nat.find_min' ⟨n, hn⟩ hy⟩


/--
[well_ordering_nat](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/SetTheory/Basic.lean)
-/
public abbrev SetTheory.well_ordering_nat := @_root_.well_ordering_nat_path



/--
[induction_principle](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/SetTheory/Basic.lean)
-/
@[path]
private lemma induction_principle_path
  (P : ℕ → Prop)
  {base : P 1}
  (step : ∀ m : ℕ, P m → P (m + 1)) :
-- imply
  ∀ n : ℕ, n ≥ 1 → P n := by
-- proof
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact base
    | succ k' => exact step _ (ih (by omega))


/--
[induction_principle](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/SetTheory/Basic.lean)
-/
public abbrev SetTheory.induction_principle := @_root_.induction_principle_path



/--
[set_relations](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/SetTheory/Basic.lean)
-/
@[path]
private lemma set_relations_path
  {A B : Set α} :
-- imply
  (A ⊆ B ↔ ∀ a, a ∈ A → a ∈ B) ∧ (A = B ↔ A ⊆ B ∧ B ⊆ A) ∧ (A ⊂ B ↔ A ⊆ B ∧ A ≠ B) :=
-- proof
  ⟨Iff.rfl, Set.Subset.antisymm_iff, Set.ssubset_iff_subset_ne⟩


-- created on 2026-10-23
-- updated on 2026-12-30