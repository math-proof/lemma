module
public import Def.Matrix.Matrix
@[expose] public section


/-- `A + v` broadcasts the vector `v` along the last axis of `A`, i.e. numpy `(m, n) + (n,)`
and torch `A + v` for `v` of shape `(n,)`: entrywise `(A + v) i j = A i j + v j`. -/
instance instHAddMatrixFun {m n : Type*} {α : Type*} [Add α] :
    HAdd (Matrix m n α) (n → α) (Matrix m n α) where
  hAdd A v := fun i j => A i j + v j

namespace Matrix

/-- Entrywise broadcast addition of a vector along the last axis. -/
@[simp] theorem add_fun_apply {m n : Type*} {α : Type*} [Add α]
    (A : Matrix m n α) (v : n → α) (i : m) (j : n) : (A + v) i j = A i j + v j :=
  rfl

end Matrix
