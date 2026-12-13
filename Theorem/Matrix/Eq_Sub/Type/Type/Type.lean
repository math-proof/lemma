module
public import Instance.HSub.Matrix.Type.Matrix
@[expose] public section


namespace Matrix

@[simp] theorem sub_scalar_apply [Sub α] (A : Matrix m n α) (c : α) (i : m) (j : n) :
    (A - c) i j = A i j - c :=
  rfl

end Matrix
