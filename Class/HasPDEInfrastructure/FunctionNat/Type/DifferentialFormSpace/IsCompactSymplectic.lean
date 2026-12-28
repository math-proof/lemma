module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Def.v1.Atlas.GeometryOfManifolds.code.DifferentialForms.Part2
public import Def.v1.Atlas.GeometryOfManifolds.code.ConnectionsCurvature.Part8
public import Structure.ChernConnection.Function.Function.Function.Type.Type.EqMul.EqMul.All_Eq_AddDel_Dbar.Type.Eq_Mul_Del.Eq_Del
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.KahlerManifolds
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.ConnectionsCurvature
public import Def.v1.Atlas.GeometryOfManifolds.code.AdvancedKahler.Part2
public import Structure.HasHolomorphicCorrection.ApproxHolomorphicSectionFamily.IsHolomorphicFamilyDolCorrected_family.IsExponentiallyCloseCubeRootWdnFamCorrected_family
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
