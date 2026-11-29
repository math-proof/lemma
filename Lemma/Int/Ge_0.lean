module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  [Semiring R] [PartialOrder R] [IsOrderedRing R]
  {n : ℕ} :
-- imply
  (n : R) ≥ 0 := by
-- proof
  apply Nat.cast_nonneg


-- created on 2025-04-12
-- updated on 2026-11-29
