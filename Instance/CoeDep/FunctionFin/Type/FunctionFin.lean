module
public import Mathlib.Basic.Logic.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Tactic.TypeStar


@[expose] public section


/-- Cast the index of a `Fin m → α` once that equality is a `Fact`. -/
instance instCoeDepFunFin {m m' : ℕ} {α : Type*} [Fact (m = m')]
    (A : Fin m → α) :
    CoeDep (Fin m → α) A (Fin m' → α) where
  coe := cast (congrArg (fun k => Fin k → α) Fact.out) A
