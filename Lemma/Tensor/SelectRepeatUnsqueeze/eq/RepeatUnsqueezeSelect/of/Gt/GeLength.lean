import Lemma.Tensor.SEqRepeatS.of.SEq
import Lemma.Tensor.SelectRepeat.as.RepeatSelect.of.Gt.GtLength
import Lemma.Tensor.SelectUnsqueeze.as.UnsqueezeSelect.of.Gt.GeLength
open Bool List Tensor


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h_k : s.length ≥ k)
  (h_d : k > d)
  (X : Tensor α s)
  (i : Fin s[d])
  (n : ℕ) :
-- imply
  ((X.unsqueeze k).repeat ⟨k, by grind⟩ n).select ⟨d, by grind⟩ ⟨i, by grind⟩ ≃ ((X.select ⟨d, by omega⟩ i).unsqueeze (k - 1)).repeat ⟨k - 1, by grind⟩ n := by
-- proof
  rw [SelectRepeat.eq.Cast_RepeatSelect.of.Gt.GtLength (by grind) h_d (X.unsqueeze k) ⟨i, by grind⟩]
  have h_d_length : s.length > d := by grind
  apply SEqCast.of.SEq.Eq
  ·
    simp [EraseIdxSet.eq.SetEraseIdx.of.Gt h_d]
    simp [EraseIdxInsertIdx.eq.InsertIdxEraseIdx.of.Gt.GtLength h_d_length h_d 1]
  ·
    apply SEqRepeatS.of.SEq
    have := SelectUnsqueeze.as.UnsqueezeSelect.of.Gt.GeLength h_k h_d X i
    apply this.trans
    simp
    rfl

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (h_k : s.length ≥ k)
  (h_d : k > d)
  (X : NDArray α s)
  (i : Fin s[d])
  (n : ℕ) :
-- imply
  ((X.unsqueeze k).repeat ⟨k, by grind⟩ n).select ⟨d, by grind⟩ ⟨i, by grind⟩ ≃ ((X.select ⟨d, by omega⟩ i).unsqueeze (k - 1)).repeat ⟨k - 1, by grind⟩ n := by
-- proof
  rw [SelectRepeat.eq.Cast_RepeatSelect.of.Gt.GtLength.ndarray (by grind) h_d (X.unsqueeze k) ⟨i, by grind⟩]
  have h_d_length : s.length > d := by grind
  apply SEqCast.of.SEq.Eq
  ·
    simp [EraseIdxSet.eq.SetEraseIdx.of.Gt h_d]
    simp [EraseIdxInsertIdx.eq.InsertIdxEraseIdx.of.Gt.GtLength h_d_length h_d 1]
  ·
    apply SEqRepeatS.of.SEq.ndarray
    have := SelectUnsqueeze.as.UnsqueezeSelect.of.Gt.GeLength.ndarray h_k h_d X i
    apply this.trans
    simp
    rfl


-- created on 2025-11-29
-- updated on 2026-12-20
