import Lemma.Bool.Imp_And.Imp
open Bool


@[path]
private lemma main
  {a b : α}
  {p : α → Prop}
-- given
  (h : a = b → p a) :
-- imply
  a = b → p b := by
-- proof
  intro h_eq
  have h_And := (Imp_And.Imp h) h_eq
  exact h_And.left ▸ h_And.right

@[path]
private lemma subst
  {a b : α}
  {p : α → Prop}
-- given
  (h : a = b → p a) :
-- imply
  a = b → p b := by
-- proof
  intro h_eq
  have h_And := (Imp_And.Imp h) h_eq
  exact h_And.left ▸ h_And.right


-- created on 2018-11-23
