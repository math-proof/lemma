module
public import Def.v1.Atlas.AlgebraicGeometryI.code.ZariskiSheafCohomology.Part3
@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace


namespace ZariskiSheafCohomology

/-- The Zariski cohomology functor is additive in its sheaf argument. -/
instance zariskiCohomologyFunctor_additive (X : Scheme) (n : ℕ) :
    (zariskiCohomologyFunctor X n).Additive := by
  unfold zariskiCohomologyFunctor
  change (Sheaf.functorH (Opens.grothendieckTopology X.toTopCat) n).Additive
  infer_instance

end ZariskiSheafCohomology
