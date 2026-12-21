module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/--
Adapted from [FreyPackage](https://github.com/anthropics/fermats-last-theorem/blob/main/Definitions/Def_FLTPrelim_FreyPackage.lean).
Copyright (c) 2024 Kevin Buzzard, Ruben Van de Velde, Pietro Monticone.
Released under the Apache License 2.0.
-/
def Nat.IsFreyTriple (a b c : ℤ) (p : ℕ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ p.Prime ∧ 5 ≤ p ∧ a ^ p + b ^ p = c ^ p ∧
    a.gcd b = 1 ∧ a % 4 = 3 ∧ 2 ∣ b
