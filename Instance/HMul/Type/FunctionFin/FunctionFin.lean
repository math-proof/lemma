module
public import Mathlib.Data.Nat.Init
@[expose] public section


/-- `c * a` multiplies every entry of `a : Fin n → α` by the scalar `c`. -/
instance instHMulFinFunLeft {n : ℕ} {α : Type u} [Mul α] : HMul α (Fin n → α) (Fin n → α) where
  hMul c a := fun i => c * a i
