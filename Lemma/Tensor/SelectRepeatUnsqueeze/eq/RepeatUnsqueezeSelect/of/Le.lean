import Lemma.Tensor.SEqRepeatS.of.SEq
import Lemma.Tensor.SelectRepeat.as.RepeatSelect.of.Lt
import Lemma.Tensor.SelectUnsqueeze.as.UnsqueezeSelect.of.Le
open Bool List Tensor


@[path]
private lemma main
  {s : List ℕ}
  {d : Fin s.length}
  {k : ℕ}
-- given
  (h_k : k ≤ d)
  (X : Tensor α s)
  (i : Fin s[d])
  (n : ℕ) :
-- imply
  ((X.unsqueeze k).repeat ⟨k, by grind⟩ n).select ⟨d + 1, by grind⟩ ⟨i, by grind⟩ ≃ ((X.select ⟨d, by omega⟩ i).unsqueeze k).repeat ⟨k, by grind⟩ n := by
-- proof
  rw [SelectRepeat.eq.Cast_RepeatSelect.of.Lt (d := ⟨d + 1, by grind⟩) (by grind) (X.unsqueeze k) ⟨i, by grind⟩]
  have h_k_lt : k < d + 1 := by omega
  have h_k_length : s.length ≥ k := by omega
  have h_i := i.is_lt
  apply SEqCast.of.SEq.Eq
  ·
    simp [EraseIdxSet.eq.SetEraseIdx.of.Lt h_k_lt]
    simp [EraseIdxInsertIdx.eq.InsertIdxEraseIdx.of.Lt.GeLength h_k_length h_k_lt]
  ·
    apply SEqRepeatS.of.SEq
    have := SelectUnsqueeze.as.UnsqueezeSelect.of.Le h_k X i
    apply this.trans
    simp
    rfl

@[path]
private lemma ndarray
  {s : List ℕ}
  {d : Fin s.length}
  {k : ℕ}
-- given
  (h_k : k ≤ d)
  (X : NDArray α s)
  (i : Fin s[d])
  (n : ℕ) :
-- imply
  ((X.unsqueeze k).repeat ⟨k, by grind⟩ n).select ⟨d + 1, by grind⟩ ⟨i, by grind⟩ ≃ ((X.select ⟨d, by omega⟩ i).unsqueeze k).repeat ⟨k, by grind⟩ n := by
-- proof
  rw [SelectRepeat.eq.Cast_RepeatSelect.of.Lt.ndarray (d := ⟨d + 1, by grind⟩) (by grind) (X.unsqueeze k) ⟨i, by grind⟩]
  have h_k_lt : k < d + 1 := by omega
  have h_k_length : s.length ≥ k := by omega
  have h_i := i.isLt
  apply SEqCast.of.SEq.Eq
  ·
    simp [EraseIdxSet.eq.SetEraseIdx.of.Lt h_k_lt]
    simp [EraseIdxInsertIdx.eq.InsertIdxEraseIdx.of.Lt.GeLength h_k_length h_k_lt]
  ·
    apply SEqRepeatS.of.SEq.ndarray
    have := SelectUnsqueeze.as.UnsqueezeSelect.of.Le.ndarray h_k X i
    apply this.trans
    simp
    rfl


-- created on 2025-11-17
-- updated on 2026-12-20
