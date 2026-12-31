import Lemma.Int.Ne.Ne
open Int


@[path]
private lemma main
  [AddGroupWithOne Z]
  [CharZero Z]
  {a b : ℕ}
-- given
  (h : a ≠ b) :
-- imply
  (a : Z) ≠ (b : Z) := by
-- proof
  have h' : (a : ℤ) ≠ (b : ℤ) := by
    simp_all
  have := Ne.Ne (R := Z) h'
  simp_all


-- created on 2025-10-16
