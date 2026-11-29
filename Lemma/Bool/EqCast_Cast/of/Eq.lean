import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.EqCast_Cast.of.Eq)
- [comm](?lemma=Bool.EqCast_Cast.of.Eq)
-/
@[path, comm]
private lemma main
  {α β : Type u}
-- given
  (h : α = β)
  (a : α) :
-- imply
  cast h.symm (cast h a) = a := by
-- proof
  simp


-- created on 2025-06-28
