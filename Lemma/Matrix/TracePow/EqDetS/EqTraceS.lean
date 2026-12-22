import Initialize.Tactic.Attr.Basic
import Notation.Algebra.Power
import Syntax.LinearAlgebra.Matrix.Pow


/--
[Matrix_trace_pow_eq_of_trace_eq_of_det_eq](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Matrix_trace_pow_eq_of_trace_eq_of_det_eq.lean)
-/
@[path]
private lemma main
  [CommRing R]
  {M N : R ^ [2, 2]}
  {k : ℕ}
-- given
  (h_tr : M.trace = N.trace)
  (h_det : M.det = N.det) :
-- imply
  (M ^ k).trace = (N ^ k).trace := by
-- proof
  refine k.strong_induction_on ?_
  intro k ih
  if hk0 : k = 0 then
    simp [hk0, Matrix.trace_one]
  else if hk1 : k = 1 then
    simpa [hk1] using h_tr
  else
    have h_rec : ∀ (X : R ^ [2, 2]) (n : ℕ), (X ^ (n + 2)).trace =
        X.trace * (X ^ (n + 1)).trace - X.det * (X ^ n).trace := by
      intro X n
      have h_sq : X² = X.trace • X - X.det • (1 : R ^ [2, 2]) := by
        ext i j
        simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
          Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        fin_cases i <;> fin_cases j <;> simp <;> ring
      have h_pow : X ^ (n + 2) = X ^ n * X² := by rw [← pow_add]
      rw [h_pow, h_sq, Matrix.mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ,
        Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    rw [show k = k - 2 + 2 by omega, h_rec M (k - 2), h_rec N (k - 2), h_tr, h_det,
      ih (k - 2 + 1) (by omega), ih (k - 2) (by omega)]


-- created on 2026-10-23
-- updated on 2026-12-22
