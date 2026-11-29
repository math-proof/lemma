module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {n : ℕ} :
-- imply
  Int.negSucc n = -(n + 1 : ℕ) := by
-- proof
  apply Int.negSucc_eq


-- created on 2025-06-19
-- updated on 2026-11-29
