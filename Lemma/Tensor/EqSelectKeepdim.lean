import Lemma.Tensor.EqSelectRepeatUnsqueeze.of.Lt.GeLength
import Instance.Data.Tensor.Tensor
import Lemma.Nat.NotLt.is.Ge
import Lemma.List.Lt_LengthInsertIdxEraseIdx.GtLength
import Lemma.List.EqEraseIdx.LeLength
import Def.Tensor_EraseIdx.Tensor
open Bool List Tensor


@[path]
private lemma main
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (X : Tensor α (s.eraseIdx d))
  (i : Fin s[d]) :
-- imply
  X.keepdim.select d i = X := by
-- proof
  unfold Tensor.keepdim
  simp
  have h_length := LengthInsertIdxEraseIdx.eq.Length.of.GtLength d.isLt 1
  have h_set : (((s.eraseIdx d).insertIdx d 1).set d (s[d] * ((s.eraseIdx d).insertIdx d 1)[d])) = s := by
    simp [EqSetInsertIdxEraseIdx.of.GtLength]
  have := SelectCast.eq.Cast_Select.of.Eq (i := ⟨i, by simp⟩) (d := ⟨d, by rw [LengthSet.eq.Length]; omega⟩) h_set (X := ((X.unsqueeze d).repeat ⟨d, by simp [h_length]⟩ s[d]))
  simp at this
  rw [this]
  apply EqCast.of.SEq.Eq
  ·
    simp [EqSetInsertIdxEraseIdx.of.GtLength]
  ·
    apply EqSelectRepeatUnsqueeze.of.Lt.GeLength
    repeat grind

@[path]
private lemma ndarray
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (X : NDArray α (s.eraseIdx d))
  (i : Fin s[d]) :
-- imply
  X.keepdim.select d i = X := by
-- proof
  unfold NDArray.keepdim
  simp
  have h_length := LengthInsertIdxEraseIdx.eq.Length.of.GtLength d.isLt 1
  have h_set : (((s.eraseIdx d).insertIdx d 1).set d (s[d] * ((s.eraseIdx d).insertIdx d 1)[d])) = s := by
    simp [EqSetInsertIdxEraseIdx.of.GtLength]
  have := SelectCast.eq.Cast_Select.of.Eq.ndarray (i := ⟨i, by simp⟩) (d := ⟨d, by rw [LengthSet.eq.Length]; omega⟩) h_set (X := ((X.unsqueeze d).repeat ⟨d, by simp [h_length]⟩ s[d]))
  simp at this
  rw [this]
  apply EqCast.of.SEq.Eq
  ·
    simp [EqSetInsertIdxEraseIdx.of.GtLength]
  ·
    apply EqSelectRepeatUnsqueeze.of.Lt.GeLength.ndarray
    repeat grind


-- created on 2025-12-04
-- updated on 2026-12-25
