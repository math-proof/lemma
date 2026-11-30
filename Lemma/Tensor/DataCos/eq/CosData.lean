import Def.Data.Tensor.Cos
import Instance.Data.Fin.Trigonometric
import Instance.Data.Tensor.Cos
import Instance.Data.Vector.Functions


@[path]
private lemma main
  [Cos α]
-- given
  (X : Tensor α s) :
-- imply
  X.cos.data = X.data.cos :=
-- proof
  rfl

@[path]
private lemma ndarray
  [Cos α]
-- given
  (X : NDArray α s) :
-- imply
  X.cos.data = X.data.cos :=
-- proof
  rfl


-- created on 2026-09-02
-- updated on 2026-11-29
