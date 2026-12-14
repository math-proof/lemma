import Instance.Data.Tensor.Tensor
import Lemma.Tensor.ProdTake_1.eq.Length.of.GtLength
import Lemma.Vector.GetMap.eq.UFnGet.of.Lt
import Lemma.Tensor.Length.eq.HeadD.of.GtLength_0
import Lemma.Bool.EqCast.of.SEq
import Lemma.Vector.GetSplitAt_1.eq.GetUnflattenCast
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Vector.GetUnflatten.eq.Get_AddMul
open Tensor Vector Bool List


/--
attribute generated:
- [path](?lemma=Tensor.EqGet0_0)
- [fin](?lemma=Tensor.EqGet0_0.fin)
-/
@[path, fin]
private lemma main
  [Zero α]
-- given
  (i : Fin (0 : Tensor α s).length) :
-- imply
  (0 : Tensor α s)[i] = 0 := by
-- proof
  simp [GetElem.getElem]
  simp [Tensor.get]
  simp [Tensor.toVector]
  have h_i := i.isLt
  have h_i := ProdTake_1.eq.Length.of.GtLength h_i
  simp [GetElem.getElem]
  rw [GetCast.eq.Get.of.Eq.fin]
  ·
    rw [GetMap.eq.UFnGet.of.Lt.fin]
    apply Eq.of.EqDataS
    simp [EqData0'0]
    apply EqCast.of.SEq
    rw [GetSplitAt_1.eq.GetUnflattenCast.fin (0 : List.Vector α s.prod) ⟨i, by simp_all⟩]
    apply SEq.of.All_EqGetS.Eq.fin (by simp)
    intro j
    have h_j := j.isLt
    simp at h_j
    simp [EqGet0_0.fin ⟨j, h_j⟩ (α := α)]
    have h_eq := Prod.eq.MulProdS s 1
    rw [GetUnflatten.eq.Get_AddMul.fin (cast (congrArg (List.Vector α) h_eq) (0 : List.Vector α s.prod)) ⟨i, by simp_all⟩ j]
    rw [GetCast.eq.Get.of.Eq.fin h_eq]
    simp [EqGet0_0.fin]
  ·
    rw [h_i]
    apply Length.eq.HeadD.of.GtLength_0 (by omega)

@[path]
private lemma ndarray
  [Zero α]
-- given
  (i : Fin (0 : NDArray α s).length) :
-- imply
  (0 : NDArray α s)[i] = 0 := by
-- proof
  cases s with
  | nil =>
    exact i.elim0
  | cons n s =>
    apply congrArg NDArray.mk
    funext j
    rfl


-- created on 2025-10-12
-- updated on 2026-12-14
