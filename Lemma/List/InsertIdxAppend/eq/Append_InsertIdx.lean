module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
-- given
  (a b : List α)
  (i : ℕ)
  (x : α) :
-- imply
  (a ++ b).insertIdx (a.length + i) x = a ++ b.insertIdx i x := by
-- proof
  induction a <;>
    simp_all [Nat.add_right_comm]


-- created on 2025-06-09
-- updated on 2026-11-30
