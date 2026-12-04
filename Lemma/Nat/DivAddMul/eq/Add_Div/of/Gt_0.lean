import Initialize.Tactic.Attr.Basic
open Nat


@[path]
private lemma left
-- given
  (h : c > 0)
  (a b : ℕ) :
-- imply
  (c * a + b) / c = a + b / c :=
-- proof
  Nat.mul_add_div h a b

@[path]
private lemma main
-- given
  (h : c > 0)
  (a b : ℕ) :
-- imply
  (a * c + b) / c = a + b / c := by
-- proof
  rw [mul_comm]
  apply left h


-- created on 2025-10-21
-- updated on 2026-12-04
