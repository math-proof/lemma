module
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Basic
public import Class.Data.Set.Add
public import Class.Data.Nat.GCD.Intfunc
public import Abbrev.Probability.Process.StochasticProcessTypes.Part2
public import Class.RowStochastic.Type.Fintype.Matrix
public import Class.StochasticIrreducible.Type.Fintype.DecidableEq.Matrix.RowStochastic
@[expose] public section
open Finset Matrix WithLp Set


instance svec_mul_smat_is_svec {S : Type u} [Fintype S]
    (μ : S → ℝ) [hμ : StochasticVec μ] (P : Matrix S S ℝ) [hP : RowStochastic P] :
    StochasticVec (μ ᵥ* P) where
  nonneg j := by
    have : 0 ≤ ∑ i, μ i * P i j :=
      sum_nonneg fun i _ => mul_nonneg (hμ.nonneg i) ((hP.stochastic i).nonneg j)
    simpa [Matrix.vecMul, dotProduct] using this
  rowsum := by
    change ∑ j, ∑ i, μ i * P i j = 1
    rw [sum_comm]
    calc
        ∑ i, ∑ j, μ i * P i j
      _ = ∑ i, μ i * ∑ j, P i j := by
          apply sum_congr rfl; intro i _; rw [← mul_sum]
      _ = ∑ i, μ i := by
          apply sum_congr rfl; intro i _; rw [(hP.stochastic i).rowsum, mul_one]
      _ = 1 := hμ.rowsum
