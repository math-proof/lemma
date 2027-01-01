module
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Subst
public import Syntax.Subst


/--
`Subst` is reducible, so `Subst f a = f a` holds by `rfl`.
-/
@[path, simp]
private lemma eq_app
-- given
  (f : α → β) (a : α) :
-- imply
  «Subst» f a = f a := by
-- proof
  rfl


-- created on 2026-11-23
