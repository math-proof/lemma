module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.ZariskiSheafCohomology.Part4
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace ZariskiSheafCohomology
public section


/--
[subsingleton_cohomology_of_isZero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ZariskiSheafCohomology.lean)
-/
@[path]
private lemma main
  {X : Scheme}
  {F : Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat}
  {n : ℕ}
-- given
  (h : Limits.IsZero F) :
-- imply
  Subsingleton (F.H n) :=
-- proof
  Sheaf.subsingleton_H_of_isZero h n


-- created on 2026-10-23
-- updated on 2026-11-30
