import Lemma.Tensor.DataGet.eq.Get.of.EqData_Flatten
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.DataGet.eq.GetUnflattenData)
- [fin](?lemma=Tensor.DataGet.eq.GetUnflattenData.fin)
-/
@[path, fin]
private lemma main
-- given
  (X : Tensor α (n :: s))
  (i : Fin n) :
-- imply
  X[i].data = X.data.unflatten[i] :=
-- proof
  DataGet.eq.Get.of.EqData_Flatten (v := X.data.unflatten) (X := X) (by erw [EqFlattenUnflatten]) i

@[path]
private lemma ndarray
-- given
  (X : NDArray α (n :: s))
  (i : Fin n) :
-- imply
  X[i].data = Function.unflatten X.data i := by
-- proof
  apply DataGet.eq.Get.of.EqData_Flatten.ndarray
    (v := Function.unflatten X.data) (X := X) _ i
  funext k
  exact (congrArg X.data (finProdFinEquiv.apply_symm_apply k)).symm


-- created on 2025-11-01
-- updated on 2026-12-12
