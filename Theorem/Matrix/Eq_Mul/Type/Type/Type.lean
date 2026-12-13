module
public import Instance.HMul.Matrix.Type.Matrix
@[expose] public section


namespace Matrix

@[simp] theorem mul_scalar_apply [Mul α] (A : Matrix m n α) (c : α) (i : m) (j : n) :
    (A * c) i j = A i j * c :=
  rfl

end Matrix
