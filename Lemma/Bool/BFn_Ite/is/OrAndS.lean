import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.BFn_Ite.is.OrAndS)
- [comm](?lemma=Bool.OrAndS.is.BFn_Ite)
- [mp](?lemma=Bool.And_Eq.ou.AndNot_Eq.Eq_Ite)
- [mpr](?lemma=Bool.BFn_Ite.of.OrAndS)
-/
@[path, comm, mp, mpr]
private lemma main
  [Decidable p]
-- given
  (R : α → β → Prop)
  (x : α)
  (a b : β) :
-- imply
  R x (if p then
    a
  else
    b) ↔ R x a ∧ p ∨ R x b ∧ ¬p := by
-- proof
  grind


-- created on 2025-01-12
-- updated on 2026-12-15
