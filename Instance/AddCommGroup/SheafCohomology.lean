module
public import Def.v1.Atlas.AlgebraicGeometryI.code.ZariskiSheafCohomology
@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace


namespace ZariskiSheafCohomology

/-- The sheaf cohomology groups inherit an additive abelian group structure. -/
noncomputable instance sheafCohomology_addCommGroup (X : Scheme) (n : ℕ) :
    AddCommGroup (sheafCohomology X n) := by
  unfold sheafCohomology; infer_instance

end ZariskiSheafCohomology
