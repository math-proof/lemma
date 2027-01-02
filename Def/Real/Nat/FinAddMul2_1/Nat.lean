module
public import Mathlib.Topology.UnitInterval
@[expose] public section


/-- Left end of gap cell `i` of family `q`, in z-units. -/
noncomputable def ksGap (n : ℕ) (q : Fin (2 * n + 1)) (i : ℕ) : ℝ :=
  (i : ℝ) * (2 * (n : ℝ) + 1) + (q.val : ℝ)
