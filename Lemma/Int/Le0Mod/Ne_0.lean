import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {d : ℤ}
-- given
  (h : d ≠ 0)
  (n : ℤ):
-- imply
  0 ≤ n % d := by
-- proof
  apply Int.emod_nonneg -- Apply the theorem `Int.emod_nonneg` which states that for any integers `n` and `d ≠ 0`, `0 ≤ n % d`.
  assumption


-- created on 2025-03-18
-- updated on 2026-12-31
