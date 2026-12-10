module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ProbabilisticMethodsInCombinatorics.code.Chapter9.ChromaticConcentration
open MeasureTheory Measure SimpleGraph Real ChromaticConcentration


/--
[DiffOnlyAt.symm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter9/ChromaticConcentration.lean)
-/
@[path]
private lemma main
  {G G' : SimpleGraph V}
  {v : V}
-- given
  (h : DiffOnlyAt G G' v) :
-- imply
  DiffOnlyAt G' G v := by
-- proof
  intro a b ha hb
  exact (h a b ha hb).symm


-- created on 2026-10-23
-- updated on 2026-12-10
