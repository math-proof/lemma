import Lemma.Hyperreal.InfinitesimalDiv.InfiniteDiv
import Lemma.Hyperreal.NotInfinite.Infinitesimal
open Hyperreal


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h : (a / b) → ∞) :
-- imply
  ¬(b / a) → ∞ := by
-- proof
  apply NotInfinite.Infinitesimal
  apply InfinitesimalDiv.InfiniteDiv h


-- created on 2025-12-21
