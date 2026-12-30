import Lemma.Vector.HEq.All_Eq.Eq
import Lemma.Tensor.DataSum.eq.Sum_Data
import Lemma.Tensor.DataSum_0.eq.SumSplitAtData
import Lemma.Vector.GetCast_Map.eq.UFnGet.of.Eq.Lt
import Lemma.Vector.Sum.eq.Sum_Get
open Fin Tensor Vector Set


/--
attribute generated:
- [path](?lemma=Tensor.Sum_0.eq.Sum_Get)
- [fin](?lemma=Tensor.Sum_0.eq.Sum_Get.fin)
-/
@[path, fin]
private lemma main
  [AddCommMonoid α]
-- given
  (X : Tensor α (n :: s)) :
-- imply
  X.sum 0 = ∑ i : Fin n, X[i] := by
-- proof
  apply Eq.of.EqDataS
  rw [DataSum_0.eq.SumSplitAtData]
  simp [GetElem.getElem]
  apply Eq.trans (Sum.eq.Sum_Get (X.data.splitAt 1))
  apply Eq.trans _ (Sum_Data.eq.DataSum Finset.univ (A := fun i : Fin n => X[i]))
  congr
  repeat simp
  apply HEq.All_Eq.Eq (by simp)
  intro i
  simp [GetElem.getElem, Tensor.get, Tensor.toVector]
  erw [GetCast_Map.eq.UFnGet.of.Eq.Lt.fin (by apply i.isLt) (by simp)]
  rfl

@[path]
private lemma ndarray
  [AddCommMonoid α]
-- given
  (X : NDArray α (n :: s)) :
-- imply
  X.sum 0 = ∑ i : Fin n, X[i] := by
-- proof
  apply congrArg NDArray.mk
  change (X.sum 0).data = (∑ i : Fin n, X[i]).data
  rw [DataSum_0.eq.SumSplitAtData.ndarray]
  have data_sum {n : ℕ} (rows : Fin n → NDArray α s) :
    (∑ i, rows i).data = ∑ i, (rows i).data := by
    induction n with
    | zero => simp; rfl
    | succ n ih =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      exact congrArg ((rows 0).data + ·) (ih fun i => rows i.succ)
  erw [data_sum]
  change _ = ∑ i : Fin n, (X.get i).data
  erw [← List.sum_ofFn]
  apply congrArg List.sum
  apply List.ext_getElem
  ·
    erw [List.length_ofFn, List.length_ofFn]
    simp
  ·
    intro i hi hj
    erw [List.getElem_ofFn, List.getElem_ofFn]
    funext j
    apply congrArg X.data
    apply Fin.ext
    simp [Nat.add_comm, Nat.mul_comm]


-- created on 2025-07-13
-- updated on 2026-12-29
