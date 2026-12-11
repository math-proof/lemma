module

public import Def.Logic.SEq
public import Notation.Logic.HEqual

@[expose] public section

/-- `a ＝ b` for `Fin`-indexed functions is `Function.SEq`: the lengths agree and the
functions are heterogeneously equal. -/
instance instHEqualFinFun {α : Type u} {n m : ℕ} : HEqual (Fin n → α) (Fin m → α) where
  hEqual := Function.SEq
