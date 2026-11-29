import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.OrEqSAdd.is.OrEqS_Sub)
- [comm](?lemma=Int.OrEqSAdd.is.OrEqS_Sub)
- [mp](?lemma=Int.OrEqSAdd.is.OrEqS_Sub)
- [mpr](?lemma=Int.OrEqSAdd.is.OrEqS_Sub)
-/
@[path, comm, mp, mpr]
private lemma main
  [AddGroup α]
  {x a b c : α} :
-- imply
  x + a = b ∨ x + a = c ↔ x = b - a ∨ x = c - a := by
-- proof
  simp [eq_sub_iff_add_eq]


-- created on 2018-11-28
-- updated on 2026-10-26
