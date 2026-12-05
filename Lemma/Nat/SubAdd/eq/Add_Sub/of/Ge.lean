module
public import Initialize.Tactic.Attr.Basic


@[path, comm]
private lemma main
  {b c : ℕ}
-- given
  (h : b ≥ c)
  (a : ℕ) :
-- imply
  a + b - c = a + (b - c) :=
-- proof
  Nat.add_sub_assoc h a


-- created on 2025-03-31
-- updated on 2026-12-05
