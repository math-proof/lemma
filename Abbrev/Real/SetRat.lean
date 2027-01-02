module
public import Mathlib
@[expose] public section


/-- Now to develop analogous results for the Mathlib reals. -/
abbrev Real.toSet_Rat (x:ℝ) : Set ℚ := { q | (q:ℝ) < x }
