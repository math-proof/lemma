import Instance.Data.Tensor.Defs.Part2
import Instance.HMul.FunctionFin.Type.FunctionFin


@[path]
private lemma main
  [Mul α]
-- given
  (X : Tensor α s)
  (a : α) :
-- imply
  (X * a).data = X.data * a :=
-- proof
  rfl

@[path]
private lemma ndarray
  [Mul α]
-- given
  (X : NDArray α s)
  (a : α) :
-- imply
  (X * a).data = X.data * a :=
-- proof
  rfl

@[path]
private lemma head
  [Mul α]
-- given
  (A : Tensor α s)
  (B : Tensor α []) :
-- imply
  (A * B).data = A.data * B.data[0] :=
-- proof
  rfl

@[path]
private lemma ndarray_head
  [Mul α]
-- given
  (A : NDArray α s)
  (B : NDArray α []) :
-- imply
  (A * B).data = A.data * B.data ⟨0, by simp⟩ :=
-- proof
  rfl


-- created on 2025-12-01
-- updated on 2026-11-29
