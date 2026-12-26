module
public import Class.Probability.Process.StochasticProcessTypes.Part2
@[expose] public section
open Finset Matrix WithLp Set


instance smat_mul_smat_is_smat {S : Type u} [Fintype S]
    (P Q : Matrix S S ℝ) [hP : RowStochastic P] [hQ : RowStochastic Q] :
    RowStochastic (P * Q) where
  stochastic i := by
    refine ⟨?nonneg, ?rowsum⟩
    · intro j
      have : 0 ≤ ∑ k, P i k * Q k j :=
        sum_nonneg fun k _ =>
          mul_nonneg (hP.stochastic i |>.nonneg k) (hQ.stochastic k |>.nonneg j)
      simpa [Matrix.mul_apply] using this
    · calc
          ∑ j, (P * Q) i j
        _ = ∑ j, ∑ k, P i k * Q k j := by simp [Matrix.mul_apply]
        _ = ∑ k, ∑ j, P i k * Q k j := by rw [sum_comm]
        _ = ∑ k, P i k * ∑ j, Q k j := by
            apply sum_congr rfl; intro k _; simp [mul_sum]
        _ = ∑ k, P i k := by
            apply sum_congr rfl; intro k _; simp [(hQ.stochastic k).rowsum]
        _ = 1 := (hP.stochastic i).rowsum
