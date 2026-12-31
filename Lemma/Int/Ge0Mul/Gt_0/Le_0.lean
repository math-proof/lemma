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
  (h₀ : x ≤ 0)
  (h₁ : y > 0) :
-- imply
  0 ≥ x * y := by
-- proof
  obtain hx | hx := Lt.ou.Eq.of.Le h₀
  ·
    apply Le.of.Lt
    apply Gt0Mul.Gt_0.Lt_0 hx h₁
  ·
    simp_all


-- created on 2025-03-23
-- updated on 2026-12-31
