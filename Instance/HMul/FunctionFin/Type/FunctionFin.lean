module
public import Mathlib.Data.Nat.Init
@[expose] public section


/-- `a * c` multiplies every entry of `a : Fin n → α` by the scalar `c`. -/
instance instHMulFinFun {n : ℕ} {α : Type u} [Mul α] : HMul (Fin n → α) α (Fin n → α) where
  hMul a c := fun i => a i * c
