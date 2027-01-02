module
public import Mathlib.Topology.UnitInterval
@[expose] public section


/-- Index of the good interval containing `t` for family `q`. -/
noncomputable def ksIdx (n N : ℕ) (q : Fin (2 * n + 1)) (t : ℝ) : ℕ :=
  ⌊((N : ℝ) * t + 2 * (n : ℝ) - (q.val : ℝ)) / (2 * (n : ℝ) + 1)⌋₊
