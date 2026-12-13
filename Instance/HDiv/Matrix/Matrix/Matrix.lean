module

public import Mathlib.LinearAlgebra.Matrix.Defs

@[expose] public section

namespace Matrix

variable {m n : Type*} {α : Type*}

/-- Entrywise division of a matrix by a matrix (numpy `A / B`, torch elementwise divide). -/
instance instHDivMatrixMatrix [Div α] : HDiv (Matrix m n α) (Matrix m n α) (Matrix m n α) where
  hDiv A B := fun i j => A i j / B i j

@[simp] theorem div_matrix_apply [Div α] (A B : Matrix m n α) (i : m) (j : n) :
    (A / B) i j = A i j / B i j :=
  rfl

end Matrix
