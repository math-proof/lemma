import Lemma.Hyperreal.InfinitesimalDiv.of.NotInfinite.Infinite
import Lemma.Hyperreal.NotInfinite.of.Infinitesimal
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
  apply InfinitesimalDiv.of.NotInfinite.Infinite _ h_b
  apply NotInfinite.of.Infinitesimal h_a


-- created on 2025-12-20
