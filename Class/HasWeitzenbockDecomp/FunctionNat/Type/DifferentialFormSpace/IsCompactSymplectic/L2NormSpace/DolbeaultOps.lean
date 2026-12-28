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
public import Class.HasGaussianPeakData.FunctionNat.Type.DifferentialFormSpace.IsCompactSymplectic.SymplecticManifold.AlmostComplexStr.IsCompatibleACS
@[expose] public section
open DifferentialFormSpace


/-- Abstract Weitzenböck decomposition data on a compact symplectic manifold:
a Green correction, its holomorphicity property, a spectral-gap squared
bound, and a uniform spectral-gap constant $c_G$. -/
class HasWeitzenbockDecomp
    (Ω : ℕ → Type*) {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    [IsCompactSymplectic Ω VF]
    (l2 : L2NormSpace Ω (inst := inst))
    (dol : DolbeaultOps (inst := inst)) where
  greenCorrection : ℕ → Ω 0 → Ω 0
  green_holomorphic : ∀ (k : ℕ) (_hk : k ≠ 0) (s : Ω 0),
    dol.delbar (s + greenCorrection k s) = 0
  green_l2_sq_bound : ∀ (k : ℕ) (_hk : k ≠ 0) (s : Ω 0),
    ∃ (c : ℝ), c > 0 ∧
      l2.l2norm (greenCorrection k s) * l2.l2norm (greenCorrection k s) ≤
        c / (k : ℝ) * (l2.l2norm (dol.delbar s) * l2.l2norm (dol.delbar s))
  c_G : ℝ
  c_G_pos : c_G > 0
  uniform_l2_bound : ∀ (k : ℕ) (_hk : k ≠ 0) (s : Ω 0),
    l2.l2norm (greenCorrection k s) * l2.l2norm (greenCorrection k s) ≤
      c_G / (k : ℝ) * (l2.l2norm (dol.delbar s) * l2.l2norm (dol.delbar s))
