import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Fin
import Initialize.Tactic.Attr.Basic
import Syntax.Term.Pow_Prod
open Matrix Equiv
set_option maxHeartbeats 400000


/-- The block-swap permutation matrix `(1 : α ^ ((m + n) × (m + n))).submatrix id
(finRotate (m + n) ^ m)` has determinant `(-1) ^ (m * n)`. -/
@[path]
private lemma main
  [CommRing α]
  {m n : ℕ} :
-- imply
  Matrix.det ((1 : α ^ ((m + n) × (m + n))).submatrix id
    (finRotate (m + n) ^ m : Perm (Fin (m + n)))) =
    (-1) ^ (m * n) := by
-- proof
  rw [Matrix.det_permute', Matrix.det_one, mul_one]
  rw [map_pow, sign_finRotate, ← pow_mul]
  have hmul : (m + n - 1) * m = m * n + m * (m - 1) := by
    cases m with
    | zero =>
      grind
    | succ k =>
      grind
  rw [hmul]
  have even_mul_pred : Even (m * (m - 1)) := by
    cases m with
    | zero =>
      grind
    | succ k =>
      simpa [mul_comm, Nat.succ_eq_add_one] using Nat.even_mul_succ_self k
  rw [pow_add, even_mul_pred.neg_one_pow]
  simp [Int.cast_neg, Int.cast_one]


-- created on 2026-12-31
