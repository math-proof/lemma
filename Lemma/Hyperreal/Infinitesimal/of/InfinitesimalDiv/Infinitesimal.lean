import Lemma.Hyperreal.Infinite.of.InfinitesimalDiv.NotInfinitesimal
import Lemma.Hyperreal.NotInfinite.of.Infinitesimal
open Hyperreal


/--
the hypotheses are arranged in the constructor order of multiplication a / b * b

attribute generated:
- [path](?lemma=Hyperreal.Infinitesimal.of.InfinitesimalDiv.Infinitesimal)
- [mt](?lemma=Hyperreal.Infinitesimal.of.InfinitesimalDiv.Infinitesimal)
- [mt 1](?lemma=Hyperreal.Infinitesimal.of.InfinitesimalDiv.Infinitesimal)
-/
@[path, mt, mt 1]
private lemma main
  [NeZero (b : ℝ*)]
  {a : ℝ*}
-- given
  (h : (a / b) → 0)
  (h_a : b → 0) :
-- imply
  a → 0 := by
-- proof
  contrapose! h_a
  have this := Infinite.of.InfinitesimalDiv.NotInfinitesimal (not_lt.mpr h_a) h
  apply le_of_not_gt
  exact NotInfinitesimal.of.Infinite this


-- created on 2025-12-20
