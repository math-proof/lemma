import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {n b : ℕ}
-- given
  (i : Fin b)
  (h : b ≤ n) :
-- imply
  ↑i < n :=
-- proof
  i.val_lt_of_le h


-- created on 2025-12-31
-- updated on 2026-12-20
