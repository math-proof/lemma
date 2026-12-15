import Lemma.Bool.Imp_And.Imp
open Bool


@[path]
private lemma main
  {a b : α}
  {p : Prop}
  {q : α → Prop}
-- given
  (h : ((a = b) ∧ p) → q a) :
-- imply
  ((a = b) ∧ p) → q b := by
-- proof
  intro hab
  exact hab.left ▸ (Imp_And.Imp h hab).right


-- created on 2018-06-11
-- updated on 2026-12-15
