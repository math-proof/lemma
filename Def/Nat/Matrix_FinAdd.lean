module
public import Def.Nat.Type.Type
public import Mathlib.Data.Matrix.Basic
@[expose] public section


/--
Even/odd gather on `Fin (d + d)`:
row `k < d` is `δ(j, 2k)`, and row `k ≥ d` is `δ(j, 2(k - d) + 1)`.
-/
def Nat.interleave {α : Type*} [NatCast α] (d : ℕ) : Matrix (Fin (d + d)) (Fin (d + d)) α :=
  Matrix.of fun k j =>
    if (k : ℕ) < d then
      (KroneckerDelta (j : ℕ) (2 * (k : ℕ)) : α)
    else
      (KroneckerDelta (j : ℕ) (2 * ((k : ℕ) - d) + 1) : α)
