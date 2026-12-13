module
public import Lemma.Nat.Eq.HEq
public import Lemma.Bool.HEq.is.EqCast.of.Eq
open Bool Nat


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
  (h : a ≍ b) :
-- imply
  cast (Eq.HEq h) a = b :=
-- proof
  EqCast.of.HEq.Eq (Eq.HEq h) h


-- created on 2025-07-16
-- updated on 2026-12-14
