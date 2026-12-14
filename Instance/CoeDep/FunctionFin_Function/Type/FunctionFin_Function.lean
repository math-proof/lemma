module
public import Mathlib.Basic.Logic.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Tactic.TypeStar


@[expose] public section


/-- Cast the row index of a `Fin m → Fin n → α` once that equality is a `Fact`. -/
instance instCoeDepFunFinRowFun {m m' n : ℕ} {α : Type*} [Fact (m = m')]
    (A : Fin m → Fin n → α) :
    CoeDep (Fin m → Fin n → α) A (Fin m' → Fin n → α) where
  coe := cast (congrArg (fun k => Fin k → Fin n → α) Fact.out) A
