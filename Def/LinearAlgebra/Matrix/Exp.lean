module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Class.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-- Entrywise exponential. `A.exp` is this map: `(A.exp) i j = Exp.exp (A i j)`. -/
noncomputable def Matrix.exp {m n : Type*} {α : Type*} [Exp α]
    (A : Matrix m n α) : Matrix m n α :=
  fun i j => Exp.exp (A i j)
