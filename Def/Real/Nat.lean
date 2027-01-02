module
public import Mathlib.Topology.UnitInterval
@[expose] public section


/-- The contraction factor `θ = (2n+1)/(2n+2)`. -/
noncomputable def ksTheta (n : ℕ) : ℝ := (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)
