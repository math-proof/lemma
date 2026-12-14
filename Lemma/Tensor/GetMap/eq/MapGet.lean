import Lemma.Tensor.DataGet.eq.GetUnflattenData
open Tensor Vector List


/--
attribute generated:
- [path](?lemma=Tensor.GetMap.eq.MapGet)
- [fin](?lemma=Tensor.GetMap.eq.MapGet.fin)
- [comm](?lemma=Tensor.MapGet.eq.GetMap)
- [fin.comm](?lemma=Tensor.MapGet.eq.GetMap.fin)
-/
@[path, fin, comm, fin.comm]
private lemma main
  {X : Tensor α s}
-- given
  (f : α → β)
  (i : Fin X.length) :
-- imply
  (X.map f)[i]'(by grind) = X[i].map f := by
-- proof
  match s with
  | [] =>
    have h_i := i.isLt
    unfold Tensor.length at h_i
    simp_all
  | n :: s =>
    unfold Tensor.map
    apply Eq.of.EqDataS
    simp [GetElem.getElem]
    repeat erw [DataGet.eq.GetUnflattenData.fin]
    simp
    ext j
    repeat erw [GetUnflatten.eq.Get_AddMul.fin]
    simp [Foldr.eq.Prod]
    erw [GetMap.eq.UFnGet.fin]
    erw [GetMap.eq.UFnGet.fin]
    congr 1
    apply Get_AddMul.eq.GetUnflatten.fin

@[path, comm]
private lemma ndarray
  {X : NDArray α s}
-- given
  (f : α → β)
  (i : Fin X.length) :
-- imply
  (X.map f)[i]'(by grind) = X[i].map f := by
-- proof
  match s with
  | [] => exact Fin.elim0 i
  | n :: s => rfl


-- created on 2025-12-23
-- updated on 2026-12-14
