import Lemma.Nat.Le.is.Lt.ou.Eq
import Lemma.Nat.Le.of.Lt
import Lemma.Nat.LtMul.Lt_0.Gt_0
open Nat Int


@[path]
private lemma main
  [MulZeroClass α]
  [PartialOrder α]
  [PosMulStrictMono α]
  {x y : α}
-- given
  (h₀ : x > 0)
  (h₁ : y ≤ 0) :
-- imply
  x * y ≤ 0 := by
-- proof
  obtain hy | hy := Lt.ou.Eq.of.Le h₁
  .
    apply Le.of.Lt
    apply LtMul.Lt_0.Gt_0 h₀ hy
  .
    simp_all


-- created on 2018-02-08
