import Lemma.Hyperreal.NotInfinite.Infinitesimal
import Lemma.Hyperreal.Infinite.is.InfinitePos.ou.InfiniteNeg
open Hyperreal


/--
attribute generated:
- [path](?lemma=Hyperreal.FunctionNot_PlusInfty.Infinitesimal)
- [mt](?lemma=Hyperreal.NotInfinitesimal.NotFunctionNot_PlusInfty)
-/
@[path, mt]
private lemma main
  {x : ℝ*}
-- given
  (h : x → 0) :
-- imply
  ¬x → +∞ := by
-- proof
  have h := NotInfinite.Infinitesimal h
  let ⟨h, h'⟩ := NotInfinitePos.NotInfiniteNeg.of.NotInfinite h
  assumption


-- created on 2025-12-27
-- updated on 2027-01-01
