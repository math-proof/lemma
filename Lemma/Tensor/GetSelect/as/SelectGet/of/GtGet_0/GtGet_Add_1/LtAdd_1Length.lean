import Lemma.Tensor.LengthSelect.eq.Get_0.of.GtGet.GtLength.Gt_0
import Lemma.Tensor.SEqGetS.of.SEq.GtLength
import Lemma.Tensor.Select.as.Stack_Select.of.LtAdd_1Length
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetSelect.as.SelectGet.of.GtGet_0.GtGet_Add_1.LtAdd_1Length)
- [comm](?lemma=Tensor.SelectGet.as.GetSelect.of.GtGet_0.GtGet_Add_1.LtAdd_1Length)
- [cast](?lemma=Tensor.GetSelect.eq.Cast_SelectGet.of.GtGet_0.GtGet_Add_1.LtAdd_1Length)
-/
@[path, comm, cast]
private lemma main
-- given
  (h_d : d + 1 < s.length)
  (h_i : i < s[d + 1])
  (h_j : j < s[0])
  (X : Tensor α s) :
-- imply
  (X.select ⟨d + 1, h_d⟩ ⟨i, by simpa⟩).get ⟨j, by rw [LengthSelect.eq.Get_0.of.GtGet.GtLength.Gt_0 (by simp) (by simpa) (by simpa)]; simpa⟩ ≃ (X.get ⟨j, by simpa [Length.eq.Get_0.of.GtLength_0 (by omega) X]⟩).select ⟨d, by grind⟩ ⟨i, by simpa⟩ := by
-- proof
  cases s with
  | nil => simp at h_d
  | cons n s =>
    have := Select.as.Stack_Select.of.LtAdd_1Length h_d X ⟨i, h_i⟩
    have h_i' : j < (X.select ⟨d + 1, h_d⟩ ⟨i, by simpa⟩).length := by
      rwa [LengthSelect.eq.Get_0.of.GtGet.GtLength.Gt_0 (by linarith)]
    have he := EqGetStack.fin (fun k : Fin n => X[k].select ⟨d, by simp at h_d ⊢; omega⟩ ⟨i, by simpa using h_i⟩) ⟨j, h_j⟩
    have := SEqGetS.of.SEq.GtLength.fin h_i' this
    apply (congrArg (fun Z => (X.select ⟨d + 1, h_d⟩ ⟨i, by simpa⟩).get ⟨j, by assumption⟩ ≃ Z) he).mp
    exact this

@[path, comm, cast]
private lemma ndarray
-- given
  (h_d : d + 1 < s.length)
  (h_i : i < s[d + 1])
  (h_j : j < s[0])
  (X : NDArray α s) :
-- imply
  (X.select ⟨d + 1, h_d⟩ ⟨i, by simpa⟩).get ⟨j, by rw [LengthSelect.eq.Get_0.of.GtGet.GtLength.Gt_0.ndarray (by simp) (by simpa) (by simpa)]; simpa⟩ ≃ (X.get ⟨j, by simpa [Length.eq.Get_0.of.GtLength_0.ndarray (by omega) X]⟩).select ⟨d, by grind⟩ ⟨i, by simpa⟩ := by
-- proof
  cases s with
  | nil => simp at h_d
  | cons n s =>
    have := Select.as.Stack_Select.of.LtAdd_1Length.ndarray h_d X ⟨i, h_i⟩
    have h_i' : j < (X.select ⟨d + 1, h_d⟩ ⟨i, by simpa⟩).length := by
      rwa [LengthSelect.eq.Get_0.of.GtGet.GtLength.Gt_0.ndarray (by linarith)]
    have he := EqGetStack.ndarray (fun k : Fin n => X[k].select ⟨d, by simp at h_d ⊢; omega⟩ ⟨i, by simpa using h_i⟩) ⟨j, h_j⟩
    have := SEqGetS.of.SEq.GtLength.ndarray h_i' this
    apply (congrArg (fun Z => (X.select ⟨d + 1, h_d⟩ ⟨i, by simpa⟩).get ⟨j, by assumption⟩ ≃ Z) he).mp
    exact this


-- created on 2025-11-07
-- updated on 2026-12-22
