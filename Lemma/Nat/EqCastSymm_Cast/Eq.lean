import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.EqCastSymm_Cast.Eq)
- [comm](?lemma=Nat.EqCastSymm_Cast.Eq)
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
-- updated on 2026-12-14
