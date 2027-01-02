module
public import Theorem.Analysis.Calculus.Borel.Part4
@[expose] public section


/-- A uniform bound for the `k`-th derivative of `g a m`, from compact support. -/
noncomputable def Real.Calculus.Borel.gBound (a : ℕ → ℝ) (m k : ℕ) : ℝ :=
  Classical.choose ((g_hasCompactSupport a m).exists_bound_iteratedFDeriv (g_contDiff a m) k)
