module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Int.NegSucc.eq.NegCoeAdd_1
open Int
public section


@[path]
private lemma main
  {n : ℕ} :
-- imply
  Int.negSucc n = -(n + 1) := by
-- proof
  apply NegSucc.eq.NegCoeAdd_1


-- created on 2025-03-27
-- updated on 2026-11-29
