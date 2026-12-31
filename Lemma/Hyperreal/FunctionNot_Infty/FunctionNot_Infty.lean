import Lemma.Hyperreal.NotInfinite
import Lemma.Hyperreal.NotInfiniteMul.of.NotInfinite.NotInfinite
open Hyperreal Nat


@[path]
private lemma main
  {x : ℝ*}
-- given
  (h : ¬x → ∞)
  (r : ℝ) :
-- imply
  ¬(x * r) → ∞ := by
-- proof
  apply NotInfiniteMul.of.NotInfinite.NotInfinite h
  apply NotInfinite

@[path]
private lemma left
  {x : ℝ*}
-- given
  (r : ℝ)
  (h : ¬x → ∞) :
-- imply
  ¬(r * x) → ∞ := by
-- proof
  rw [mul_comm]
  apply main h


-- created on 2025-12-17
-- updated on 2026-12-04
