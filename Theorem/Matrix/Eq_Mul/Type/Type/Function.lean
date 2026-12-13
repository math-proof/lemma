module
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Instance.SMul.Function.Matrix
@[expose] public section


namespace Matrix

variable {m n : Type*} {α : Type*}

@[simp] theorem vec_smul_apply [Mul α] (v : n → α) (A : Matrix m n α) (i : m) (j : n) :
    (v • A) i j = v j * A i j :=
  rfl

end Matrix
