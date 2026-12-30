import Lemma.Tensor.DataSum_0.eq.SumSplitAtData
import Lemma.Vector.Sum.of.SEq
import Lemma.Vector.GetCast.eq.Get.of.Eq
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.HeadDataSum.eq.SumData)
- [comm](?lemma=Tensor.SumData.eq.HeadDataSum)
-/
@[path, comm]
private lemma main
  [Add α] [Zero α]
-- given
  (X : Tensor α [n]) :
-- imply
  (X.sum 0).data.head = X.data.sum := by
-- proof
  rw [DataSum_0.eq.SumSplitAtData]
  simp
  unfold List.Vector.splitAt
  simp
  erw [Head.eq.Get_0.fin]
  erw [GetSum.eq.SumMapGet.fin]
  apply Sum.of.SEq
  apply SEq.of.All_EqGetS.Eq.fin
  ·
    intro i
    have h_i := i.isLt
    erw [GetMap.eq.UFnGet.fin]
    erw [GetUnflatten.eq.Get_AddMul.fin]
    erw [GetCast.eq.Get.of.Eq.fin (by simp)]
    simp
  ·
    simp

@[path, comm]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (X : NDArray α [n]) :
-- imply
  (X.sum 0).data ⟨0, by simp⟩ = (List.ofFn X.data).sum := by
-- proof
  rw [DataSum_0.eq.SumSplitAtData.ndarray]
  have h_apply {m : ℕ} (rows : List (Fin m → α)) (j : Fin m) :
    rows.sum j = (rows.map (· j)).sum := by
    induction rows with
    | nil => rfl
    | cons row rows ih => simp only [List.sum_cons, Pi.add_apply, List.map_cons, ih]
  erw [h_apply, List.map_ofFn]
  unfold Function.comp Function.splitAt
  apply congrArg List.sum
  apply List.ext_getElem
  · exact (List.length_ofFn.trans List.length_ofFn.symm)
  ·
    intro i h₁ h₂
    simp only [List.getElem_ofFn]
    apply congrArg X.data
    apply Fin.ext
    simp


-- created on 2026-04-24
-- updated on 2026-12-29
