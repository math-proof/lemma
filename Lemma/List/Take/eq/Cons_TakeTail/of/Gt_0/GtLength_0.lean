module
public import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {s : List α}
  {i : ℕ}
-- given
  (h : s.length > 0)
  (h_i : i > 0) :
-- imply
  s.take i = s[0] :: s.tail.take (i - 1) := by
-- proof
  match s with
  | [] => exact False.elim (Nat.lt_irrefl 0 h)
  | s₀ :: s =>
    cases i with
    | zero => exact False.elim (Nat.lt_irrefl 0 h_i)
    | succ i => grind


-- created on 2025-07-05
-- updated on 2026-12-05
