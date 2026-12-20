import Initialize.Tactic.Attr.Basic


/--
The last-row index shifted by the window width, minus one, stays below the
sequence length.
-/
@[path]
private lemma main
  [NeZero (n : ℕ)]
  [NeZero (l : ℕ)]
-- given
  (i : Fin (n - l ⊓ n + 1)) :
-- imply
  i.val + l ⊓ n - 1 < n :=
-- proof
  Nat.lt_of_lt_of_le
    (Nat.pred_lt (Nat.ne_of_gt (Nat.lt_of_lt_of_le
      (le_min (NeZero.one_le (n := l)) (NeZero.one_le (n := n))) (Nat.le_add_left _ _))))
    (Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq (Nat.add_lt_add_right i.isLt (l ⊓ n))
      (by rw [Nat.add_right_comm, Nat.sub_add_cancel inf_le_right])))


-- created on 2026-12-20
