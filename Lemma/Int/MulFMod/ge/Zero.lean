import Lemma.Int.Le0MulFmod.Gt_0
import Lemma.Int.Le0MulFmod.Lt_0
import Lemma.Nat.Eq.of.NotLt.NotGt
open Int Nat


@[path]
private lemma main
  {n d : ℤ} :
-- imply
  n.fmod d * d ≥ 0 := by
-- proof
  by_cases h : d > 0
  apply Le0MulFmod.Gt_0 h
  by_cases h' : d < 0
  apply Le0MulFmod.Lt_0 h'
  have := Eq.of.NotLt.NotGt h' h
  rw [this]
  simp


-- created on 2025-03-23
