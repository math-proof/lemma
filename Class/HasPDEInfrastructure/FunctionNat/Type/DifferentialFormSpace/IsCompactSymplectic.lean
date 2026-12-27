module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Structure.v1.Atlas.GeometryOfManifolds.code.ConnectionsCurvature.Part7
public import Structure.v1.Atlas.GeometryOfManifolds.code.AdvancedKahler.Part6
@[expose] public section
open DifferentialFormSpace


/-- The PDE infrastructure required to run the Green-correction construction:
a weighted derivative sup-norm, an $L^2$-norm, the Dolbeault operator, and a
recipe for producing `GreenCorrectionInput` for any section family. -/
class HasPDEInfrastructure
    (Ω : ℕ → Type*) (VF : Type*) [inst : DifferentialFormSpace Ω VF]
    [IsCompactSymplectic Ω VF] where
  wdn : WeightedDerivSupNorm Ω (inst := inst)
  l2 : L2NormSpace Ω (inst := inst)
  dol : DolbeaultOps (inst := inst)
  greenCorrection : ∀ (fam : ApproxHolomorphicSectionFamily (inst := inst)),
    GreenCorrectionInput wdn l2 dol fam
