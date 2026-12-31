import Lemma.List.DropTakePermute.eq.Get_0.GtLength
open List


@[path]
private lemma main
  [MulOneClass α]
  {s : List α}
-- given
  (h : s.length > d) :
-- imply
  (((s.permute ⟨0, by linarith⟩ d).take (d + 1)).drop d).prod = s[0] := by
-- proof
  simp [DropTakePermute.eq.Get_0.GtLength h]


-- created on 2025-10-22
