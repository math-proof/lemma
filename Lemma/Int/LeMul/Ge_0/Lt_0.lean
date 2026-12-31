import Lemma.Nat.Le.is.Lt.ou.Eq
import Lemma.Nat.Le.of.Lt
import Lemma.Nat.Gt0Mul.Gt_0.Lt_0
open Nat Int


@[path]
private lemma main
  [MulZeroClass α]
  [PartialOrder α]
  [MulPosStrictMono α]
  {x y : α}
-- given
  (h₀ : x < 0)
  (h₁ : y ≥ 0) :
-- imply
  x * y ≤ 0 := by
-- proof
  obtain hy | hy := Eq.ou.Lt.of.Ge h₁
  .
    aesop
  .
    apply Le.of.Lt
    apply Gt0Mul.Gt_0.Lt_0 h₀ hy


-- created on 2018-02-09
-- updated on 2025-03-24
