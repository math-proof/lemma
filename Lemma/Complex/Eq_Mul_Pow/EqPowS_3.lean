import Lemma.Complex.ArgPow.eq.SubMul_Arg
import Notation.Algebra.Power
open Complex


@[path]
private lemma main
  {A B : ℂ}
-- given
  (h : A³ = B³) :
-- imply
  let ω := (I * (2 * π / 3)).exp
  let k := ⌈3 * arg A / (2 * π) - 1 / 2⌉ - ⌈3 * arg B / (2 * π) - 1 / 2⌉
  A = B * ω ^ k := by
-- proof
  intro ω k
  have harg : arg (A³) = arg (B³) := by rw [h]
  have hA3 := ArgPow.eq.SubMul_Arg A 3
  have hB3 := ArgPow.eq.SubMul_Arg B 3
  have hd : (3 : ℝ) * (arg A - arg B) = 2 * π * k := by
    have := harg
    rw [hA3, hB3] at this
    simp [k] at this ⊢
    linarith
  have hθ : arg A - arg B = 2 * π * k / 3 := by
    have hπ : (3 : ℝ) ≠ 0 := by norm_num
    field_simp [hπ]
    linarith
  rw [Eq_MulNorm_ExpMulIArg (z := A), Eq_MulNorm_ExpMulIArg (z := B)]
  have hnorm : ‖A‖ = ‖B‖ := by
    have hp : ‖A‖³ = ‖B‖³ := by
      simpa [norm_pow] using congrArg norm h
    have hfac :
      ‖A‖³ - ‖B‖³ =
        (‖A‖ - ‖B‖) * (‖A‖² + ‖A‖ * ‖B‖ + ‖B‖²) := by
      ring
    have hdiff : ‖A‖³ - ‖B‖³ = 0 := by rw [hp]; ring
    by_contra hne
    have hsub : ‖A‖ - ‖B‖ ≠ 0 := sub_ne_zero.mpr hne
    have hsum :
      ‖A‖² + ‖A‖ * ‖B‖ + ‖B‖² = 0 :=
      (mul_eq_zero.mp (hfac.symm.trans hdiff)).resolve_left hsub
    have ha : 0 ≤ ‖A‖² := sq_nonneg _
    have hb : 0 ≤ ‖B‖² := sq_nonneg _
    have hc : 0 ≤ ‖A‖ * ‖B‖ := mul_nonneg (norm_nonneg A) (norm_nonneg B)
    exact hne ((sq_eq_zero_iff.mp (le_antisymm (by linarith) ha)).trans
      (sq_eq_zero_iff.mp (le_antisymm (by linarith) hb)).symm)
  simp [hnorm]
  have hmul : (I * arg B).exp * ω ^ k = (I * arg A).exp := by
    have hz : ω ^ k = exp (↑k * (I * (2 * π / 3))) := (exp_int_mul _ k).symm
    rw [hz, ← exp_add]
    congr 1
    have : (k : ℂ) * (I * (2 * π / 3)) = I * ↑(2 * π * k / 3) := by
      simp
      ring
    rw [this, ← mul_add, ← ofReal_add]
    congr 2
    linarith [hθ]
  rw [mul_assoc, hmul]


-- created on 2018-08-28
-- updated on 2026-12-17
