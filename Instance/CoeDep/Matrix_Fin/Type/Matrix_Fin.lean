module
public import Mathlib.LinearAlgebra.Matrix.Defs


@[expose] public section


/-- Cast a matrix to another `Fin` shape once both dimensions are `Fact`s. -/
instance instCoeDepMatrixFinBoth {m m' n n' : ℕ} {α : Type*} [Fact (m = m')] [Fact (n = n')]
    (A : Matrix (Fin m) (Fin n) α) :
    CoeDep (Matrix (Fin m) (Fin n) α) A (Matrix (Fin m') (Fin n') α) where
  coe := cast (congrArg₂ (fun a b => Matrix (Fin a) (Fin b) α) Fact.out Fact.out) A

/-- Cast the row index of a `Fin`-matrix once that equality is a `Fact`. -/
instance instCoeDepMatrixFinRow {m m' n : ℕ} {α : Type*} [Fact (m = m')]
    (A : Matrix (Fin m) (Fin n) α) :
    CoeDep (Matrix (Fin m) (Fin n) α) A (Matrix (Fin m') (Fin n) α) where
  coe := cast (congrArg (fun a => Matrix (Fin a) (Fin n) α) Fact.out) A

/-- Cast the column index of a `Fin`-matrix once that equality is a `Fact`. -/
instance instCoeDepMatrixFinCol {m n n' : ℕ} {α : Type*} [Fact (n = n')]
    (A : Matrix (Fin m) (Fin n) α) :
    CoeDep (Matrix (Fin m) (Fin n) α) A (Matrix (Fin m) (Fin n') α) where
  coe := cast (congrArg (fun b => Matrix (Fin m) (Fin b) α) Fact.out) A
