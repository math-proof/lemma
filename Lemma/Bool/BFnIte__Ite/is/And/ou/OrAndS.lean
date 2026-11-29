import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.BFnIte__Ite.is.And.ou.OrAndS)
- [comm](?lemma=Bool.BFnIte__Ite.is.And.ou.OrAndS)
- [mp](?lemma=Bool.BFnIte__Ite.is.And.ou.OrAndS)
- [mpr](?lemma=Bool.BFnIte__Ite.is.And.ou.OrAndS)
-/
@[path, comm, mp, mpr]
private lemma main
  [Decidable p]
  [Decidable q]
  {R : α → β → Prop}
  {x : β}
  {a b c : α} :
-- imply
  R (if p then
    a
  else if q then
    b
  else
    c) x ↔ R a x ∧ p ∨ R b x ∧ q ∧ ¬p ∨ R c x ∧ ¬(p ∨ q) := by
-- proof
  grind


-- created on 2025-08-02
-- updated on 2026-10-26
