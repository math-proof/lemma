module
public import Def.v1.Atlas.BooleanFunctions.code.Talagrand
open Finset BigOperators BooleanFourier


/--
[fourierCoeff_empty_eq_expect](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/Poincare.lean)
-/
@[path]
private lemma fourierCoeff_empty_eq_expect_aux
  {n : ℕ}
  {f : BoolFn n} :
-- imply
  BooleanFourier.fourierCoeff f ∅ = expect f := by
-- proof
  unfold BooleanFourier.fourierCoeff BooleanFourier.expect chi
  simp [Finset.prod_empty]

/--
[variance_eq_sum_fourierCoeff_sq_nonempty](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/Poincare.lean)
-/
@[path]
private lemma variance_eq_sum_fourierCoeff_sq_nonempty_aux
  {n : ℕ}
  {f : BoolFn n} :
-- imply
  variance f = ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (· ≠ ∅), (fourierCoeff f S)² := by
-- proof
  have hparseval := parseval (f := f)
  have hsplit : ∑ S : Finset (Fin n), (fourierCoeff f S)² =
    (fourierCoeff f ∅)² +
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (· ≠ ∅),
      (fourierCoeff f S)² := by
    have h := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Finset (Fin n)))
      (fun S => S = ∅)
      (fun S => (fourierCoeff f S)²)
    rw [← h]
    congr 1
    simp [Finset.sum_filter, Finset.sum_ite_eq']
  have hempty : fourierCoeff f ∅ = expect f := fourierCoeff_empty_eq_expect_aux
  unfold variance
  have hE_sq : expect (fun x => f x ^ 2) = ∑ S : Finset (Fin n), (fourierCoeff f S)² := by
    have : expect (fun x => f x ^ 2) = 1 / (2 : ℝ) ^ n * ∑ x : Fin n → Bool, f x ^ 2 := by
      rfl
    rw [this, ← hparseval]
  rw [hE_sq, hsplit, hempty]
  ring

/--
[poincare_inequality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/Poincare.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {f : BoolFn n} :
-- imply
  variance f ≤ totalInfluenceReal f := by
-- proof
  rw [variance_eq_sum_fourierCoeff_sq_nonempty_aux]
  rw [totalInfluenceReal_eq_sum_card_fourierCoeff_sq]
  calc
    _ ≤ ∑ S ∈ Finset.univ.filter (· ≠ ∅), (S.card : ℝ) * (fourierCoeff f S)² := by
      apply Finset.sum_le_sum
      intro S hS
      rw [Finset.mem_filter] at hS
      have hne : S ≠ ∅ := hS.2
      have hcard : 1 ≤ S.card := Finset.Nonempty.card_pos (Finset.nonempty_of_ne_empty hne)
      have hcard_real : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
      have hsq_nonneg : (0 : ℝ) ≤ (fourierCoeff f S)² := sq_nonneg _
      simpa using mul_le_mul_of_nonneg_right hcard_real hsq_nonneg
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))),
      (S.card : ℝ) * (fourierCoeff f S)² := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro S _ _
      apply mul_nonneg
      · exact_mod_cast Nat.zero_le S.card
      · exact sq_nonneg _
    _ = ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff f S)² := by
      rfl


-- created on 2026-10-23
-- updated on 2026-12-06
