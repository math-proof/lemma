import Instance.Data.Tensor.Tensor
open Tensor


@[path]
private lemma main
-- given
  (h_pos : d > 0)
  (h_d : s.length > d)
  (h_i : i < s[d])
  (X : Tensor α s) :
-- imply
  (X.select ⟨d, h_d⟩ ⟨i, h_i⟩).length = s[0] := by
-- proof
  rw [Length.eq.Get_0.of.GtLength_0]
  ·
    simp
    rw [List.GetEraseIdx.eq.Get.of.Gt.GtLength h_d h_pos]
  ·
    simp
    rw [List.LengthEraseIdx.eq.SubLength_1.of.GtLength h_d]
    omega

@[path]
private lemma ndarray
-- given
  (h_pos : d > 0)
  (h_d : s.length > d)
  (h_i : i < s[d])
  (X : NDArray α s) :
-- imply
  (X.select ⟨d, h_d⟩ ⟨i, h_i⟩).length = s[0] := by
-- proof
  cases s with
  | nil => simp at h_d
  | cons a rest =>
    cases d with
    | zero => simp at h_pos
    | succ d => rfl


-- created on 2025-11-01
-- updated on 2026-12-10
