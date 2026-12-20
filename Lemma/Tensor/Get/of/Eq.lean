import Lemma.Tensor.Get.of.Eq.Lt
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Get.of.Eq)
- [fin](?lemma=Tensor.Get.of.Eq.fin)
-/
@[path, fin]
private lemma main
  {X Y : Tensor α (n :: s)}
-- given
  (h : X = Y) 
  (i : Fin n):
-- imply
  X[i] = Y[i] :=
-- proof
  Get.of.Eq.Lt i.isLt h

@[path]
private lemma ndarray
  {X Y : NDArray α (n :: s)}
-- given
  (h : X = Y)
  (i : Fin n):
-- imply
  X[i] = Y[i] :=
-- proof
  Get.of.Eq.Lt.ndarray i.isLt h


-- created on 2026-01-04
-- updated on 2026-12-20
