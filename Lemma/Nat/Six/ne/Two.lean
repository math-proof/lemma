module
public import Lemma.Nat.Eq.of.Eq_Nat_succ_cancel
public import Lemma.Nat.Four.ne.Zero
open Chapter2.Nat Nat


/--
[Nat.six_ne_two](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_1.lean)
-/
@[path]
private lemma main :
-- imply
  (6:Chapter2.Nat) ≠ 2 := by
-- proof
  by_contra h
  change 5++ = 1++ at h
  apply Eq.of.Eq_Nat_succ_cancel at h
  change 4++ = 0++ at h
  apply Eq.of.Eq_Nat_succ_cancel at h
  have := Four.ne.Zero
  contradiction


-- created on 2026-10-22
-- updated on 2026-12-07
