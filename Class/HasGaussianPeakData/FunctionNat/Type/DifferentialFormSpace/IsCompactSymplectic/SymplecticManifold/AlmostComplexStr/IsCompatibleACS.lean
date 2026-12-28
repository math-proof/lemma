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
public import Def.v1.Atlas.GeometryOfManifolds.code.AdvancedKahler.Part3
public import Structure.GaussianPeakData.LineBundleData.FunctionNatFunctionVF.PointwiseEval_VF.ManifoldDistVF.WeightedDerivSupNorm.L2NormSpace.All_Any_AndGt_0All_LeWeightedSupnormWdn.All_Any_EqDelbar_Section.Any_AndGt_0All_LeL2normL2Delbar_Section.All_ImpNeS.Any_AndGt_0And_All_Le_MulMul_Add1_ExpMul_SquareMdistMd.Any_AndGt_0All_ImpLeS
@[expose] public section
open DifferentialFormSpace


/-- Typeclass assumption that `GaussianPeakData` is available for a given
compact symplectic manifold with a compatible almost-complex structure. -/
class HasGaussianPeakData
    (Ω : ℕ → Type*) {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    [IsCompactSymplectic Ω VF]
    (S : SymplecticManifold Ω VF) (J : AlmostComplexStr (inst := inst))
    (hcompat : IsCompatibleACS S J) where
  peakData : GaussianPeakData S J hcompat
