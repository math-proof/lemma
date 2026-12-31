import Lemma.Hyperreal.Infinitesimal.is.InfiniteInv
import Lemma.Hyperreal.NotInfinite.Infinitesimal
open Hyperreal


/--
attribute generated:
- [path](?lemma=Hyperreal.NotInfiniteInv.Infinite)
- [mt](?lemma=Hyperreal.NotInfinite.InfiniteInv)
-/
@[path, mt]
private lemma main
  {x : ℝ*}
-- given
  (h : x → ∞) :
-- imply
  ¬x⁻¹ → ∞ := by
-- proof
  apply NotInfiniteInv.of.NotInfinitesimal
  apply NotInfinitesimal.Infinite h


-- created on 2025-12-17
-- updated on 2027-01-01
