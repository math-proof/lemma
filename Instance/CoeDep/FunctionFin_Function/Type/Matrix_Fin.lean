module
public import Mathlib.LinearAlgebra.Matrix.Defs


@[expose] public section


/-- Cast the row index of a `Fin m → Fin n → α` slice once that equality is a `Fact`. -/
instance instCoeDepFunFinRow {m m' n : ℕ} {α : Type*} [Fact (m = m')]
    (A : Fin m → Fin n → α) :
    CoeDep (Fin m → Fin n → α) A (Matrix (Fin m') (Fin n) α) where
  coe := cast (congrArg (fun k => Fin k → Fin n → α) Fact.out) A

/-- Cast a `Fin m → Fin n → α` matrix-shaped function to another `Fin` matrix shape
once both dimension equalities are `Fact`s. -/
instance instCoeDepFunFinFunMatrixFinBoth {m m' n n' : ℕ} {α : Type*}
    [Fact (m = m')] [Fact (n = n')]
    (A : Fin m → Fin n → α) :
    CoeDep (Fin m → Fin n → α) A (Matrix (Fin m') (Fin n') α) where
  coe := cast (congrArg₂ (fun a b => Fin a → Fin b → α) Fact.out Fact.out) A

/-- Cast both indices and coerce entries of a `Fin m → Fin n → α` matrix-shaped function
once the dimension equalities are `Fact`s. -/
instance (priority := low) instCoeDepFunFinFunMatrixFinBothCoe {m m' n n' : ℕ} {α β : Type*}
    [Coe α β] [Fact (m = m')] [Fact (n = n')]
    (A : Fin m → Fin n → α) :
    CoeDep (Fin m → Fin n → α) A (Matrix (Fin m') (Fin n') β) where
  coe :=
    let A' : Fin m' → Fin n' → α :=
      cast (congrArg₂ (fun a b => Fin a → Fin b → α) Fact.out Fact.out) A
    Matrix.of fun i j => (A' i j : β)
