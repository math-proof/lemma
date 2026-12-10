import Instance.Data.Tensor.Tensor
open List Tensor


@[path]
private lemma main
-- given
  (h_s : s.length > 1)
  (h_i : i < s[0])
  (X : Tensor α s) :
-- imply
  (X.get ⟨i, by simpa [Length.eq.Get_0.of.GtLength h_s X] using h_i⟩).length = s[1] := by
-- proof
  rw [Length.eq.Get_0.of.GtLength_0]
  ·
    grind
  ·
    simp
    omega

@[path]
private lemma ndarray
-- given
  (h_s : s.length > 1)
  (h_i : i < s[0])
  (X : NDArray α s) :
-- imply
  (X.get ⟨i, by simpa [Length.eq.Get_0.of.GtLength_0.ndarray (Nat.lt_trans Nat.zero_lt_one h_s) X] using h_i⟩).length = s[1] := by
-- proof
  rw [Length.eq.Get_0.of.GtLength_0.ndarray]
  ·
    grind
  ·
    simp
    omega


-- created on 2025-11-01
-- updated on 2026-12-10
