module
public import Instance.LT.Nat
open Chapter2.Nat
public section


/--
[Nat.le_of_lt](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private lemma main
  {n m:Chapter2.Nat}
-- given
  (h₀: n < m) :
-- imply
  n ≤ m :=
-- proof
  h₀.1


-- created on 2026-10-22
-- updated on 2027-01-01
