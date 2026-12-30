module
public import Initialize.Tactic.Attr.Basic
public section


@[path, comm]
private lemma main
  {z : ℤ}
-- given
  (h : z ≥ 0) :
-- imply
  z.toNat = z := by
-- proof
  apply Int.toNat_of_nonneg h


-- created on 2025-06-07
-- updated on 2026-11-29
