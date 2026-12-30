import Lemma.List.EqConsGet_0Tail.GtLength_0
import Lemma.List.GetPermute__Neg.eq.Get
import Lemma.List.TailPermute__Neg.eq.EraseIdx
open List


/--
attribute generated:
- [path](?lemma=List.Permute__Neg.eq.Cons_EraseIdx)
- [comm](?lemma=List.Cons_EraseIdx.eq.Permute__Neg)
-/
@[path, comm]
private lemma main
  {s : List α}
-- given
  (d : Fin s.length) :
-- imply
  s.permute d (-d) = s[d] :: s.eraseIdx d := by
-- proof
  have h_d := d.isLt
  have := Eq_ConsGet_0Tail.GtLength_0 (by simp; grind) (s := s.permute d (-d))
  rw [EraseIdx.eq.TailPermute__Neg, this]
  simp
  apply GetPermute__Neg.eq.Get


-- created on 2025-12-01
-- updated on 2026-12-30
