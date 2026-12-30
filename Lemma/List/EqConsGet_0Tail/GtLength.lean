import Lemma.List.EqConsGet_0Tail.GtLength_0
open List


/--
attribute generated:
- [path](?lemma=List.EqConsGet_0Tail.GtLength)
- [comm](?lemma=List.Eq_ConsGet_0Tail.GtLength)
-/
@[path, comm]
private lemma main
  {s : List α}
-- given
  (h : s.length > i) :
-- imply
  s[0] :: s.tail = s := by
-- proof
  apply EqConsGet_0Tail.GtLength_0


-- created on 2026-07-20
