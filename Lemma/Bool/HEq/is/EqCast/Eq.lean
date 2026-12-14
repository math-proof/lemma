module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.HEq.is.EqCast.Eq)
- [comm](?lemma=Bool.EqCast.is.HEq.of.Eq)
- [mp](?lemma=Bool.EqCast.of.HEq.Eq)
- [mpr](?lemma=Bool.HEq.of.EqCast.Eq)
-/
@[path, comm, mp, mpr]
private lemma main
  {a : α}
  {b : β}
-- given
  (h : α = β) :
-- imply
  a ≍ b ↔ cast h a = b := by
-- proof
  aesop

@[path, comm, mp, mpr]
private lemma Congr
  {V : α → Sort v}
  {a : V n}
  {b : V m}
-- given
  (h : m = n) :
-- imply
  b ≍ a ↔ cast (congrArg V h) b = a := by
-- proof
  aesop


-- created on 2025-07-16
-- updated on 2026-12-14
