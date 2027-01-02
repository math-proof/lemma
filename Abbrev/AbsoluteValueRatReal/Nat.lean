module
public import Mathlib.NumberTheory.Ostrowski
@[expose] public section


abbrev padicAbsoluteValueReal (p : ℕ) [Fact (Nat.Prime p)] : AbsoluteValue ℚ ℝ :=
  Rat.AbsoluteValue.padic p
