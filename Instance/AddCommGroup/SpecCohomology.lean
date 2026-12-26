module
public import Def.v1.Atlas.AlgebraicGeometryI.code.ZariskiSheafCohomology.Part2
@[expose] public section


namespace ZariskiSheafCohomology

/-- The affine sheaf cohomology groups carry an additive abelian group
structure. -/
noncomputable instance specCohomology_addCommGroup (R : CommRingCat) (n : ℕ) :
    AddCommGroup (specCohomology R n) := by
  unfold specCohomology; infer_instance

end ZariskiSheafCohomology
