module
public import Mathlib.Data.Fin.Tuple.Basic
@[expose] public section


/-- `a ++ b` concatenates the two blocks of a function `Fin (n + m) → α`. -/
instance instHAppendFinFun {n m : ℕ} {α : Type u} :
    HAppend (Fin n → α) (Fin m → α) (Fin (n + m) → α) :=
  ⟨Fin.append⟩
