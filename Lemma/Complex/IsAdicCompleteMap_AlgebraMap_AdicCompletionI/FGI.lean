import Mathlib
import Initialize.Tactic.Attr.Basic


/--
[AdicCompletion_isAdicComplete_map_algebraMap_of_fg](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AdicCompletion_isAdicComplete_map_algebraMap_of_fg.lean)
-/
@[path]
private lemma main
  [CommRing B]
  {I : Ideal B}
-- given
  (h₀ : I.FG) :
-- imply
  IsAdicComplete (I.map (algebraMap B (AdicCompletion I B))) (AdicCompletion I B) := by
-- proof
  rw [IsAdicComplete.map_algebraMap_iff]
  exact AdicCompletion.isAdicComplete h₀


-- created on 2026-10-01
-- updated on 2026-12-31
