import Instance.Data.Tensor.Sin
import Instance.Data.Fin.Trigonometric


@[path]
private lemma main
  [Sin α]
-- given
  (X : Tensor α s) :
-- imply
  X.sin.data = X.data.sin :=
-- proof
  rfl

@[path]
private lemma ndarray
  [Sin α]
-- given
  (X : NDArray α s) :
-- imply
  X.sin.data = X.data.sin :=
-- proof
  rfl


-- created on 2026-09-02
-- updated on 2026-11-29
