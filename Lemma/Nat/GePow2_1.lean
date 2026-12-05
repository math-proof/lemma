import Lemma.Nat.Pow2.gt.Zero
import Lemma.Nat.LeAdd_1.of.Lt
import Lemma.Nat.EqAdd0
import Instance.Data.Int.Integers
open Nat


@[path]
private lemma main
  {n : ℕ} :
-- imply
  2 ^ n ≥ 1 := by
-- proof
  have := Pow2.gt.Zero (n := n)
  have := Ge_Add_1.of.Gt this
  rwa [EqAdd0] at this


-- created on 2025-03-15
