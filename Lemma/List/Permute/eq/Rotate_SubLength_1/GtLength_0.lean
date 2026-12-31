import Lemma.List.Permute.eq.Append_Rotate_Min_SubLength_1.GtLength_0
open List


@[path, comm]
private lemma main
  {s : List ℕ}
-- given
  (h : s.length > 0) :
-- imply
  s.permute ⟨s.length - 1, by grind⟩ (-(s.length - 1 : ℕ)) = s.rotate (s.length - 1) := by
-- proof
  simp [Permute.eq.Append_Rotate_Min_SubLength_1.GtLength_0 h]


-- created on 2025-10-26
-- updated on 2026-12-31
