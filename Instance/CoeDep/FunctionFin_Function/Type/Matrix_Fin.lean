module
public import Mathlib.LinearAlgebra.Matrix.Defs


@[expose] public section


/-- Cast the row index of a `Fin m → Fin n → α` slice once that equality is a `Fact`. -/
instance instCoeDepFunFinRow {m m' n : ℕ} {α : Type*} [Fact (m = m')]
    (A : Fin m → Fin n → α) :
    CoeDep (Fin m → Fin n → α) A (Matrix (Fin m') (Fin n) α) where
  coe := cast (congrArg (fun k => Fin k → Fin n → α) Fact.out) A
