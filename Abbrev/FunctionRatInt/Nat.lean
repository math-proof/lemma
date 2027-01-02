module
public import Mathlib.NumberTheory.Padics.PadicNorm
@[expose] public section


abbrev padicValuation (p : ℕ) [Fact (Nat.Prime p)] : ℚ → ℤ := padicValRat p
