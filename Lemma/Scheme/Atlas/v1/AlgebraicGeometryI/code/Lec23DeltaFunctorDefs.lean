module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.Lec23DeltaFunctorDefs.Part2
open CategoryTheory Category Limits Finset Lec23DeltaFunctorDefs


/--
[SheafCohomologyData.eulerChar_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec23DeltaFunctorDefs.lean)
-/
@[path]
private lemma main
  {data : SheafCohomologyData}
  {F' F F'' : data.CohSheaf}
-- given
  (hses : data.ShortExactSeq F' F F'') :
-- imply
  data.eulerChar F = data.eulerChar F' + data.eulerChar F'' :=
-- proof
  data.eulerChar_additive F' F F'' hses


-- created on 2026-10-23
-- updated on 2026-12-10
