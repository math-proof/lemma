import Instance.Data.Tensor.Defs.Part2
import Instance.HSub.FunctionFin.Type.FunctionFin


@[path]
private lemma main
  [Sub α]
-- given
  (X : Tensor α s)
  (a : α) :
-- imply
  (X - a).data = X.data - a :=
-- proof
  rfl

@[path]
private lemma ndarray
  [Sub α]
-- given
  (X : NDArray α s)
  (a : α) :
-- imply
  (X - a).data = X.data - a :=
-- proof
  rfl


-- created on 2025-12-04
-- updated on 2026-11-29
