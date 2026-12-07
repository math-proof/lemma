module
public import Lemma.Bool.Eq.of.HEq
public import Theorem.Bool.HEq.is.EqCast.of.Eq
open Bool


/--
attribute generated:
- [path](?lemma=Bool.EqCast.of.HEq)
- [comm 1](?lemma=Bool.Eq_Cast.of.HEq)
-/
@[path, comm 1]
private lemma main
  {a : α}
  {b : β}
-- given
  (h : HEq a b) :
-- imply
  cast (Eq.of.HEq h) a = b :=
-- proof
  EqCast.of.HEq.Eq (Eq.of.HEq h) h


-- created on 2025-07-16
-- updated on 2026-12-07
