module
public import Initialize.Tactic.Attr.Basic
public section


@[path, comm]
private lemma main
  [MulOneClass α]
-- given
  (s : List α)
  (i : ℕ) :
-- imply
  (s.insertIdx i 1).prod = s.prod := by
-- proof
  induction s generalizing i <;>
    cases i <;>
      simp_all


-- created on 2025-06-08
-- updated on 2026-11-29
