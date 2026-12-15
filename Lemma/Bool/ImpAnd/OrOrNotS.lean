import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p q r : Prop}
-- given
  (h : (¬p ∨ ¬q) ∨ r) :
-- imply
  p ∧ q → r :=
-- proof
  fun hpq => h.resolve_left (fun hnpq => hnpq.elim (fun hnp => hnp hpq.1) (fun hnq => hnq hpq.2))


-- created on 2018-07-22
-- updated on 2026-12-15
