module
public import Mathlib.NumberTheory.Padics.PadicNorm
@[expose] public section


abbrev padicAbsoluteValue (p : ℕ) [Fact (Nat.Prime p)] : ℚ → ℚ := padicNorm p
