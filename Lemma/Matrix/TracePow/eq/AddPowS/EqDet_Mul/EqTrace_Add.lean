import Initialize.Tactic.Attr.Basic
import Notation.Algebra.Power
import Syntax.LinearAlgebra.Matrix.Pow


/--
[Matrix_trace_pow_eq_sum_pow](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Matrix_trace_pow_eq_sum_pow.lean)
-/
@[path]
private lemma main
  [CommRing R]
  {M : R ^ [2, 2]}
  {α β : R}
  {k : ℕ}
-- given
  (h_tr : M.trace = α + β)
  (h_det : M.det = α * β) :
-- imply
  (M ^ k).trace = α ^ k + β ^ k := by
-- proof
  refine k.strong_induction_on ?_
  intro k ih
  if hk0 : k = 0 then
    simp [hk0, Matrix.trace_one, one_add_one_eq_two]
  else if hk1 : k = 1 then
    simpa [hk1] using h_tr
  else
    have h_rec : ∀ n : ℕ, (M ^ (n + 2)).trace =
        M.trace * (M ^ (n + 1)).trace - M.det * (M ^ n).trace := by
      intro n
      have h_sq : M² = M.trace • M - M.det • (1 : R ^ [2, 2]) := by
        ext i j
        simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
          Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        fin_cases i <;> fin_cases j <;> simp <;> ring
      have h_pow : M ^ (n + 2) = M ^ n * M² := by rw [← pow_add]
      rw [h_pow, h_sq, Matrix.mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ,
        Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    rw [show k = k - 2 + 2 by omega, h_rec (k - 2), h_tr, h_det,
      ih (k - 2 + 1) (by omega), ih (k - 2) (by omega)]
    ring


-- created on 2026-10-23
-- updated on 2026-12-22
