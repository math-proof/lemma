import Lemma.Hyperreal.InfinitesimalDiv.NotInfinite.Infinite
import Lemma.Hyperreal.NotInfinite.Infinitesimal
open Hyperreal


/--
attribute generated:
- [path](?lemma=Hyperreal.InfinitesimalDiv.Infinite.Infinitesimal)
- [mt](?lemma=Hyperreal.NotInfinite.NotInfinitesimalDiv.Infinitesimal)
-/
@[path, mt]
private lemma main
  {a b : ℝ*}
-- given
  (h_a : a → 0)
  (h_b : b → ∞) :
-- imply
  (a / b) → 0 := by
-- proof
  apply InfinitesimalDiv.NotInfinite.Infinite _ h_b
  apply NotInfinite.Infinitesimal h_a


-- created on 2025-12-20
-- updated on 2026-12-31
