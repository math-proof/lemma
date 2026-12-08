module
public import Instance.GetElem.Matrix.Type.Function.Fun_True
@[expose] public section


namespace Matrix

@[simp] theorem getElem_getElem {d : ℕ} {α : Type*} (A : Matrix m (Fin d) α) (i : m)
    (j : Fin d) : A[i][j] = A i j :=
  rfl

end Matrix
