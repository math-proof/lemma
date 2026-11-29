module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.TypeStar

/-!
# `++` on `Fin n → α`

`a ++ b` for `a : Fin n → α` and `b : Fin m → α` is `Fin.append a b : Fin (n + m) → α`,
the function view of `List.Vector.append`, so a `Fun` lemma reads exactly like its vector
counterpart: `a ++ b + (c ++ d) = a + c ++ (b + d)`.
-/

@[expose] public section

/-- `a ++ b` concatenates the two blocks of a function `Fin (n + m) → α`. -/
instance instHAppendFinFun {n m : ℕ} {α : Type u} :
    HAppend (Fin n → α) (Fin m → α) (Fin (n + m) → α) :=
  ⟨Fin.append⟩
