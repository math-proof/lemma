module
public import Def.Data.Vector.Basic
@[expose] public section


/-- Pointwise product of two `Fin` vectors of lengths that need not agree definitionally.
Both factors are resized to length `n' ⊔ n` by `Function.resize`, then multiplied.
Low priority so that two vectors of one common length still use the homogeneous `Mul`. -/
instance (priority := low) instHMulFinFunFinFun {n' n : ℕ} {α : Type u} [Mul α] [Zero α] :
    HMul (Fin n' → α) (Fin n → α) (Fin (n' ⊔ n) → α) where
  hMul a b :=
    let m := n' ⊔ n
    a.resize m * b.resize m
