import Lemma.Hyperreal.StMul.eq.MulSt.of.NotInfinite
open Hyperreal Nat ArchimedeanClass


@[path]
private lemma main
  {x : ℝ*}
-- given
  (r : ℝ)
  (h : ¬x → ∞) :
-- imply
  stdPart (r * x) = r * stdPart x := by
-- proof
  rw [mul_comm]
  rw [StMul.eq.MulSt.of.NotInfinite h]
  rw [mul_comm]


-- created on 2025-12-17
-- updated on 2026-12-04
