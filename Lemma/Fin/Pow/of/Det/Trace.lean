import Mathlib
import Initialize.Tactic.Attr.Basic
import Lemma.Matrix.Primes


/--
[Matrix_trace_pow_eq_of_trace_eq_of_det_eq](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Matrix_trace_pow_eq_of_trace_eq_of_det_eq.lean)
-/
@[path]
private lemma main
  [CommRing R]
  {M N : Matrix (Fin 2) (Fin 2) R}
  {k : ℕ}
-- given
  (htr : M.trace = N.trace)
  (hdet : M.det = N.det) :
-- imply
  (M ^ k).trace = (N ^ k).trace := by
-- proof
  refine Nat.strong_induction_on k ?_
  intro k ih
  if hk0 : k = 0 then
    simp [hk0]
  else if hk1 : k = 1 then
    simpa [hk1] using htr
  else
    rw [show k = (k - 2) + 2 by omega, Matrix.trace_pow_add_two, Matrix.trace_pow_add_two, htr, hdet,
      ih (k - 1) (by omega), ih (k - 2) (by omega)]


-- created on 2026-10-23
-- updated on 2026-12-22
