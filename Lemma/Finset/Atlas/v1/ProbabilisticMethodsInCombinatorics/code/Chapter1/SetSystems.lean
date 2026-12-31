module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ProbabilisticMethodsInCombinatorics.code.Chapter1.SetSystems
open Finset Nat SetSystems
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[lym_inequality_general](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/SetSystems.lean)
-/
@[path]
private lemma main
  [Fintype α]
  {F : Finset (Finset α)}
-- given
  (hF : IsAntichain (· ⊆ ·) (F : Set (Finset α))) :
-- imply
  ∑ A ∈ F, ((Fintype.card α).choose A.card : ℚ)⁻¹ ≤ 1 :=
-- proof
  Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose hF


/--
[lym_inequality_general](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/SetSystems.lean)
-/
public abbrev SetSystems.lym_inequality_general := @_root_.main


/--
[lym_inequality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/SetSystems.lean)
-/
@[path]
private lemma lym_inequality_path
  {n : ℕ}
  {F : Finset (Finset (Fin n))}
-- given
  (hF : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) :
-- imply
  ∑ A ∈ F, (1 : ℚ) / (n.choose A.card) ≤ 1 := by
-- proof
  simp only [one_div]
  have h := main hF
  convert h using 2 with A
  simp [Fintype.card_fin]


/--
[lym_inequality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/SetSystems.lean)
-/
public abbrev SetSystems.lym_inequality := @_root_.lym_inequality_path


/--
[sperner_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/SetSystems.lean)
-/
@[path]
private lemma sperner_theorem_path
  {n : ℕ}
  {F : Finset (Finset (Fin n))}
-- given
  (hF : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) :
-- imply
  F.card ≤ n.choose (n / 2) := by
-- proof
  have hLYM : ∑ A ∈ F, ((n.choose A.card : ℚ))⁻¹ ≤ 1 := by
    have h := main hF
    simp only [Fintype.card_fin] at h
    exact h
  have hpos : (0 : ℚ) < (n.choose (n / 2)) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  have hstep : ∑ _A ∈ F, ((n.choose (n / 2) : ℚ))⁻¹ ≤ 1 := by
    calc
      ∑ _A ∈ F, ((n.choose (n / 2) : ℚ))⁻¹ ≤ ∑ A ∈ F, ((n.choose A.card : ℚ))⁻¹ := by
        apply Finset.sum_le_sum
        intro A _hA
        have hAcard : A.card ≤ n := by
          simpa [Fintype.card_fin] using A.card_le_univ
        exact inv_anti₀
          (by exact_mod_cast Nat.choose_pos hAcard)
          (by exact_mod_cast Nat.choose_le_middle A.card n)
      _ ≤ 1 := hLYM
  rw [Finset.sum_const, nsmul_eq_mul] at hstep
  rw [mul_inv_le_iff₀' hpos] at hstep
  simp only [mul_one] at hstep
  exact_mod_cast hstep


-- created on 2026-10-23
-- updated on 2026-12-30