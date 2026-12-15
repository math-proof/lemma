import Lemma.Bool.ImpEq.Subst
open Bool


@[path]
private lemma main
  {a b : α}
  {p : α → Prop} :
-- imply
  (a = b → p a) ↔ (a = b → p b) := by
-- proof
  constructor
  apply ImpEq.Subst.subst
  rw [Eq.comm (a := a) (b := b)]
  apply ImpEq.Subst.subst

@[path]
private lemma subst
  {a b : α}
  {p : α → Prop} :
-- imply
  (a = b → p a) ↔ (a = b → p b) := by
-- proof
  constructor
  apply ImpEq.Subst.subst
  rw [Eq.comm (a := a) (b := b)]
  apply ImpEq.Subst.subst


-- created on 2025-01-12
-- updated on 2026-12-15
