module
public import Def.Data.Vector.Basic
@[expose] public section


/-- Pointwise sum of two `Fin` vectors of lengths that need not agree definitionally.
Both summands are resized to length `n' ⊔ n` by `Function.resize`, then added.
Low priority so that two vectors of one common length still use the homogeneous `Add`. -/
instance (priority := low) instHAddFinFunFinFun {n' n : ℕ} {α : Type u} [Add α] [Zero α] :
    HAdd (Fin n' → α) (Fin n → α) (Fin (n' ⊔ n) → α) where
  hAdd a b :=
    let m := n' ⊔ n
    a.resize m + b.resize m
