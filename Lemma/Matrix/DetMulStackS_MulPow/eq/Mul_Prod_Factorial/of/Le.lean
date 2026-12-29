import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Vandermonde
import Lemma.Matrix.Det.eq.Prod.of.All_All_Eq_0
import Lemma.Matrix.GetMulOfOfPowNegChoose.eq.MulPowFwdDiff.of.Le
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
open scoped Matrix
open Matrix Nat


@[path]
private lemma main
  [Field R] [CharZero R]
  {d m : ℕ}
  {x δ : R}
-- given
  (h : d ≤ m) :
-- imply
  (([i < d][j < m] (x ^ (j : ℕ) * ((j : R) + δ) ^ (i : ℕ))) *
    ([k < m][j < d] ((-x) ^ (j - k : ℤ) * ((j : ℕ).choose k : R)))).det =
    x ^ (d.choose 2) * ∏ i < d, (i ! : R) := by
-- proof
  try simp only [Nat.Iio_eq_range] at *
  have hmul (i j : Fin d) :=
    GetMulOfOfPowNegChoose.eq.MulPowFwdDiff.of.Le (x := x) (δ := δ) h i j
  rw [Det.eq.Prod.of.All_All_Eq_0]
  ·
    simp only [hmul, fwdDiff_iter_eq_factorial, Pi.natCast_apply]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Fin.sum_univ_eq_sum_range (fun i => i) d, Finset.sum_range_id, ← Nat.choose_two_right,
      Fin.prod_univ_eq_prod_range (fun i => (i ! : R)) d]
  ·
    intro i j hij
    rw [hmul i j, fwdDiff_iter_pow_eq_zero_of_lt (show i < j from hij), Pi.zero_apply, mul_zero]


-- created on 2022-01-15
-- updated on 2026-10-25
