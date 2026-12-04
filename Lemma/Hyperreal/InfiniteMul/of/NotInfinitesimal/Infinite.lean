import Lemma.Hyperreal.InfiniteMul.of.Infinite.NotInfinitesimal
open Nat Hyperreal


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h_a : ¬a → 0)
  (h_b : b → ∞) :
-- imply
  (a * b) → ∞ := by
-- proof
  rw [mul_comm]
  apply InfiniteMul.of.Infinite.NotInfinitesimal h_b h_a


-- created on 2025-12-20
-- updated on 2026-12-04
