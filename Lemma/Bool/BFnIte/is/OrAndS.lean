import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.BFnIte.is.OrAndS)
- [comm](?lemma=Bool.OrAndS.is.BFnIte)
- [mp](?lemma=Bool.OrAndS.of.BFnIte)
- [mpr](?lemma=Bool.BFnIte.of.OrAndS)
-/
@[path, comm, mp, mpr]
private lemma main
  [Decidable p]
-- given
  (R : β → α → Prop)
  (x : α)
  (a b : β) :
-- imply
  R (if p then
    a
  else
    b) x ↔ R a x ∧ p ∨ R b x ∧ ¬p := by
-- proof
  grind


-- created on 2025-04-12
-- updated on 2026-10-26
