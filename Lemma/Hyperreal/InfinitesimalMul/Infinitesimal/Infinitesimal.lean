import Lemma.Hyperreal.InfinitesimalMul.NotInfinite.Infinitesimal
import Lemma.Hyperreal.NotInfinite.Infinitesimal
open Hyperreal


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h_a : a → 0)
  (h_b : b → 0) :
-- imply
  (a * b) → 0 := by
-- proof
  apply InfinitesimalMul.NotInfinite.Infinitesimal h_a
  apply NotInfinite.Infinitesimal h_b


-- created on 2025-12-09
-- updated on 2026-12-31
