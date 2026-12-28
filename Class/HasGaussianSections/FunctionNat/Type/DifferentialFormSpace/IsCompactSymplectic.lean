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
public import Structure.v1.Atlas.GeometryOfManifolds.code.AdvancedKahler
public import Class.IsKahlerForm.FunctionNat.Type.DifferentialFormSpace.Nat2
public import Class.IsVeryAmple.FunctionNat.Type.DifferentialFormSpace.LineBundleData
public import Class.IsAmple.FunctionNat.Type.DifferentialFormSpace.LineBundleData
public import Structure.ApproxHolomorphicSectionFamily.LineBundleData.FunctionNatFunctionVF
public import Class.ManifoldDist.Type
public import Class.L2NormSpace.FunctionNat.Type.DifferentialFormSpace
public import Class.WeightedDerivSupNorm.FunctionNat.Type.DifferentialFormSpace
public import Class.PointwiseEval.FunctionNat.Type.DifferentialFormSpace
public import Structure.IsUniformlyBounded.Any_All_Any_AndGt_0All_LeWeightedSupnorm
public import Structure.IsApproxHolomorphic.All_Any_EqDelbar_SectionFam.Any_AndGt_0All_LeL2norm_Delbar_SectionFam
public import Structure.IsUniformlyConcentrated.All_ImpNeS.Any_AndGt_0And_All_Le_MulMul_Add1_ExpMul_SquareMdist.Any_All_Any_AndGt_0All_LeWeightedSupnorm
public import Structure.IsHolomorphicFamily.All_EqDelbarDolSectionFam
public import Class.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds
@[expose] public section
open DifferentialFormSpace


/-- Existence axiom: a compact symplectic manifold equipped with a compatible
almost complex structure admits a family of approximately-holomorphic sections
that are simultaneously uniformly bounded, approximately holomorphic, uniformly
concentrated, and locally bounded below by Gaussian peaks. -/
class HasGaussianSections
    (Ω : ℕ → Type*) (VF : Type*) [inst : DifferentialFormSpace Ω VF]
    [IsCompactSymplectic Ω VF] where
  sections_exist :
    ∀ (S : SymplecticManifold Ω VF) (J : AlmostComplexStr (inst := inst))
      (_hcompat : IsCompatibleACS S J),
    ∃ (fam : ApproxHolomorphicSectionFamily (inst := inst)),
      IsUniformlyBounded fam ∧ IsApproxHolomorphic fam ∧
      IsUniformlyConcentrated fam ∧

      (∃ (pe : PointwiseEval Ω VF) (md : ManifoldDist VF) (c : ℝ), c > 0 ∧
        ∀ (k : ℕ) (p q : VF), md.mdist p q ≤ 1 / Real.sqrt (k : ℝ) →
          c ≤ pe.peval q (fam.section_ k p))
