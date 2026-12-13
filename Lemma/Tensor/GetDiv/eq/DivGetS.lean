import Lemma.Tensor.LengthDiv.eq.Length
import Lemma.Tensor.Length
import Lemma.Vector.DivCastS.as.Div.of.Eq
import Lemma.Vector.SplitAtDiv.eq.DivSplitAtS
open Tensor Vector List


/--
attribute generated:
- [path](?lemma=Tensor.GetDiv.eq.DivGetS)
- [fin](?lemma=Tensor.GetDiv.eq.DivGetS.fin)
-/
@[path, fin]
private lemma main
  [Div α]
  {A : Tensor α s}
-- given
  (B : Tensor α s)
  (i : Fin A.length) :
-- imply
  (A / B)[i]'(by simp [LengthDiv.eq.Length.left A B]) = A[i] / B[i]'(by simp [Length B A]) := by
-- proof
  simp [GetElem.getElem]
  simp [HDiv.hDiv]
  apply Eq.of.EqDataS
  simp [Tensor.get]
  simp [Tensor.toVector]
  simp [GetElem.getElem]
  repeat rw [GetCast.eq.Get.of.Eq.fin (by simp [ProdTake_1.eq.HeadD_1])]
  simp [Div.div]
  rw [DivCastS.eq.Cast_Div.of.Eq (by simp)]
  congr
  rw [SplitAtDiv.eq.DivSplitAtS]
  rw [GetDiv.eq.DivGetS.fin]

@[path]
private lemma ndarray
  [Div α]
  {A : NDArray α s}
-- given
  (B : NDArray α s)
  (i : Fin A.length) :
-- imply
  (A / B)[i]'(Fin.cast (Length.ndarray (A / B) A).symm i).isLt =
    A[i] / B[i]'(Fin.cast (Length.ndarray B A).symm i).isLt := by
-- proof
  cases s with
  | nil => exact Fin.elim0 i
  | cons n tail =>
    apply congrArg NDArray.mk
    funext j
    rfl


-- created on 2025-10-08
-- updated on 2026-12-13
