import Lemma.Nat.EqLength_Mul.Lt
open List Nat


@[path]
private lemma main
  {i : ℕ}
-- given
  (h : i < n) :
-- imply
  (⟨i, n, n⟩ : Slice).length n = 1 := by
-- proof
  have := EqLength_Mul.Lt h 1
  simpa


-- created on 2025-11-10
