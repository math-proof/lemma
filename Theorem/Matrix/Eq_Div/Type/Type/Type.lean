module
public import Instance.HDiv.Matrix.Type.Matrix
@[expose] public section


namespace Matrix

@[simp] theorem div_apply [Div α] (A : Matrix m n α) (c : α) (i : m) (j : n) :
    (A / c) i j = A i j / c :=
  rfl

end Matrix
