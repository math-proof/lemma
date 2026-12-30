import Lemma.List.EraseIdx.eq.Cons_EraseIdxTail.of.GtLengthTail
import Lemma.List.EqEraseIdx.of.LeLength
import Lemma.List.EqCons_Tail.of.Eq_Get_0.GtLength_0
import Lemma.List.HeadD.eq.Get_0.GtLength_0
open List


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length > 0)
  (i : ℕ) :
-- imply
  s.eraseIdx i.succ = s[0] :: s.tail.eraseIdx i := by
-- proof
  if h_i : i < s.tail.length then
    rw [EraseIdx.eq.Cons_EraseIdxTail.of.GtLengthTail h_i s[0]]
    rw [HeadD.eq.Get_0.GtLength_0 h]
  else
    simp at h_i
    repeat rw [EqEraseIdx.of.LeLength (by simpa using h_i)]
    rw [EqConsGet_0Tail.GtLength_0]


-- created on 2025-10-09
-- updated on 2026-12-30
