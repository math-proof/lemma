module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

@[expose] public section

/--
Adapted from [FreyPackage](https://github.com/anthropics/fermats-last-theorem/blob/main/Definitions/Def_FLTPrelim_FreyPackage.lean).
Copyright (c) 2024 Kevin Buzzard, Ruben Van de Velde, Pietro Monticone.
Released under the Apache License 2.0.
-/
def Nat.freyCurve (a b : ℤ) (p : ℕ) : WeierstrassCurve ℚ :=
  { a₁ := 1
    a₂ := (b ^ p - 1 - a ^ p) / 4
    a₃ := 0
    a₄ := -a ^ p * b ^ p / 16
    a₆ := 0 }
