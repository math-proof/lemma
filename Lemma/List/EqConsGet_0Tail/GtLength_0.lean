module
public import Lemma.List.EqCons_Tail.NeLength_0
public import Lemma.Nat.Ne.of.Gt
open List Nat


/--
attribute generated:
- [path](?lemma=List.EqConsGet_0Tail.GtLength_0)
- [comm](?lemma=List.Eq_ConsGet_0Tail.GtLength_0)
-/
@[path, comm]
private lemma main
  {s : List α}
-- given
  (h : s.length > 0) :
-- imply
  s[0] :: s.tail = s :=
-- proof
  EqCons_Tail.NeLength_0 (Ne.of.Gt h)


-- created on 2025-06-09
-- updated on 2026-12-06
