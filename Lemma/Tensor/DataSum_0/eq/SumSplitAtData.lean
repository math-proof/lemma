import Lemma.Bool.EqCast.of.SEq
import Lemma.Vector.EqHeadSplitAt_0
import Lemma.Vector.GetMap.eq.UFnGet
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetSum.eq.SumMapGet
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Instance.Data.Tensor.Tensor
open Bool Vector


/--
attribute generated:
- [path](?lemma=Tensor.DataSum_0.eq.SumSplitAtData)
- [comm](?lemma=Tensor.SumSplitAtData.eq.DataSum_0)
-/
@[path, comm]
private lemma main
  [Add α] [Zero α]
-- given
  (X : Tensor α (n :: s)) :
-- imply
  (X.sum 0).data = (X.data.splitAt 1).sum := by
-- proof
  unfold Tensor.sum
  simp
  apply EqCast.of.SEq
  apply SEq.of.All_EqGetS.Eq.fin (by simp)
  intro t
  have h_t := t.isLt
  rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (i := ⟨0, by grind⟩) (j := ⟨t, by grind⟩) (by grind)]
  simp
  rw [Head.eq.Get_0.fin]
  erw [GetMap.eq.UFnGet.fin]
  erw [GetSum.eq.SumMapGet.fin]
  erw [GetSum.eq.SumMapGet.fin]
  simp
  congr 1
  congr 1
  congr 1
  apply EqHeadSplitAt_0

@[path]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (X : NDArray α (n :: s)) :
-- imply
  (X.sum 0).data = (List.ofFn (Function.splitAt X.data 1)).sum := by
-- proof
  have h_cast {p q : ℕ} (h : p = q) (f : Fin p → α) (j : Fin q) :
    cast (congrArg (fun k => Fin k → α) h) f j = f (Fin.cast h.symm j) := by
    subst h
    rfl
  funext i
  unfold NDArray.sum Function.sumAxis
  dsimp only
  have h : ((n :: s).take 0).prod * (((n :: s).drop 0).drop 1).prod = ((n :: s).eraseIdx 0).prod := by simp
  rw [h_cast h]
  have hi : i.val < s.prod := i.isLt
  unfold Function.flatten Function.map Function.splitAt
  simp [finProdFinEquiv, Fin.divNat, Fin.modNat]
  apply congrArg
  apply Fin.ext
  exact Nat.mod_eq_of_lt hi


-- created on 2026-07-22
-- updated on 2026-12-29
