import Initialize.Tactic.Attr.Basic


/--
The early-row index of a left-padded causal band block is smaller than the
sequence length.
-/
@[path]
private lemma main
  {l n : ℕ}
-- given
  (i : Fin (l ⊓ n - 1)) :
-- imply
  i.val < n :=
-- proof
  Nat.lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.sub_le (l ⊓ n) 1) inf_le_right)


-- created on 2026-12-20
