import Lemma.Tensor.DataSum_0.eq.SumSplitAtData
import Lemma.Tensor.DataUnsqueeze.as.Data
import Lemma.Vector.Get.of.SEq.Lt
import Lemma.Vector.Sum.eq.Head
open Tensor Vector


@[path]
private lemma main
  [AddZeroClass α]
-- given
  (X : Tensor α s) :
-- imply
  (X.unsqueeze 0).sum 0 = X := by
-- proof
  apply Eq.of.EqDataS
  erw [DataSum_0.eq.SumSplitAtData]
  unfold List.Vector.splitAt
  simp
  erw [Sum.eq.Head]
  rw [Head.eq.Get_0.fin]
  ext i
  rw [GetUnflatten.eq.Get_AddMul.fin]
  simp
  apply Get.of.SEq.Lt.fin
  apply DataUnsqueeze.as.Data

@[path]
private lemma ndarray
  [AddZeroClass α]
-- given
  (X : NDArray α s) :
-- imply
  (X.unsqueeze 0).sum 0 = X := by
-- proof
  have hcast : ∀ {n m : ℕ} (h : n = m) (v : Fin n → α) (j : Fin m),
      cast (congrArg (fun n => Fin n → α) h) v j = v[Fin.cast h.symm j] := by
    intro n m h
    subst h
    intro v j
    rfl
  have hsum_apply {m : ℕ} (rows : List (Fin m → α)) (j : Fin m) :
    rows.sum j = (rows.map (· j)).sum := by
    induction rows with
    | nil => rfl
    | cons row rows ih =>
      simp only [List.sum_cons, Pi.add_apply, List.map_cons, List.sum_cons, ih]
  cases s with
  | nil =>
    have hsum := DataSum_0.eq.SumSplitAtData.ndarray (X := X.unsqueeze 0)
    apply ndarray_data_injective
    simp only [List.insertIdx_zero, List.eraseIdx_cons_zero] at hsum ⊢
    rw [hsum]
    funext j
    rw [hsum_apply]
    simp only [List.map_ofFn, Function.comp_def]
    simp [Function.splitAt, _root_.add_zero]
    rw [Unsqueeze.eq.TensorCast_Data.ndarray]
    dsimp only
    change (cast (congrArg (fun n => Fin n → α) (by simp [List.prod])) X.data) _ = X.data j
    rw [hcast (by simp [List.prod])]
    apply congrArg X.data
    apply Fin.ext
    rfl
  | cons n s =>
    have hsum := DataSum_0.eq.SumSplitAtData.ndarray (X := X.unsqueeze 0)
    apply ndarray_data_injective
    simp only [List.insertIdx_zero, List.eraseIdx_cons_zero] at hsum ⊢
    rw [hsum]
    funext j
    rw [hsum_apply]
    simp only [List.map_ofFn, Function.comp_def]
    simp [Function.splitAt, _root_.add_zero]
    rw [Unsqueeze.eq.TensorCast_Data.ndarray]
    dsimp only
    change (cast (congrArg (fun n => Fin n → α) (by simp [List.prod_cons])) X.data) _ = X.data j
    rw [hcast (by simp [List.prod])]
    apply congrArg X.data
    apply Fin.ext
    rfl


-- created on 2026-07-22
-- updated on 2026-12-14
