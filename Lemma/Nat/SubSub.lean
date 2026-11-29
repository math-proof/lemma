module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma Comm
  {a b c : ℕ} :
-- imply
  a - b - c = a - c - b := by
-- proof
  simp [Nat.sub_sub, add_comm]


-- created on 2025-10-12
-- updated on 2026-11-29
