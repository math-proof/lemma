module
public import Initialize.Tactic.Attr.Basic
public section


@[path, comm]
private lemma main
  {k n : ℕ}
-- given
  (h : k < n) :
-- imply
  k % n = k := by
-- proof
  apply Nat.mod_eq_of_lt h


-- created on 2025-06-02
-- updated on 2026-11-29
