module
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
@[expose] public section


/-- Coerce every entry of `v : Fin n → Fin m` to `ℤ` via its underlying `Nat` value.
`CoeOut` chains left-to-right since `m` only occurs on the source side. -/
instance instCoeOutFinFunFinInt {n m : ℕ} : CoeOut (Fin n → Fin m) (Fin n → ℤ) where
  coe v := fun i => Int.ofNat (v i).val
