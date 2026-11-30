module

public import Mathlib.Data.Matrix.Basic

public meta section

/-- All-zeros matrix `𝟘[m, n] : Matrix (Fin m) (Fin n) ℕ`. -/
syntax:max "𝟘[" term:60 ", " term:60 "]" : term

macro_rules
  | `(𝟘[$m, $n]) => `(Matrix.of fun (_ : Fin $m) (_ : Fin $n) => (0 : ℕ))
