import Lemma.Hyperreal.EqSt
import Lemma.Hyperreal.EqSt_0.of.Infinitesimal
import Lemma.Hyperreal.NotInfinitesimal.of.NeSt_0
open Hyperreal


/--
attribute generated:
- [path](?lemma=Hyperreal.Eq_0.of.Infinitesimal)
- [mt](?lemma=Hyperreal.Eq_0.of.Infinitesimal)
-/
@[path, mt]
private lemma main
  {r : ℝ}
-- given
  (h : (↑r : ℝ*) → 0) :
-- imply
  r = 0 := by
-- proof
  contrapose! h
  apply le_of_not_gt
  exact NotInfinitesimal.of.NeSt_0 (by rwa [EqSt])


-- created on 2025-12-21
