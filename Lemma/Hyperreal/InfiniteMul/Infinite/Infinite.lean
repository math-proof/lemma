import Lemma.Hyperreal.InfiniteMul.Infinite.NotInfinitesimal
import Lemma.Hyperreal.NotInfinite.Infinitesimal
open Hyperreal


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h_a : a → ∞)
  (h_b : b → ∞) :
-- imply
  (a * b) → ∞ := by
-- proof
  apply InfiniteMul.Infinite.NotInfinitesimal h_a
  apply NotInfinitesimal.Infinite h_b


-- created on 2025-12-16
-- updated on 2026-12-31
