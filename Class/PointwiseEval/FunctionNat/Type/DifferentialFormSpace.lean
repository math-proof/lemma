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
@[expose] public section
open DifferentialFormSpace


/-- Pointwise evaluation of $0$-forms (i.e. functions/sections): a map
$(x, s) \mapsto |s(x)|$ taking nonnegative values and bounded by the
weighted $C^0$ sup-norm. -/
class PointwiseEval
    (Ω : ℕ → Type*) (VF : Type*) [inst : DifferentialFormSpace Ω VF] where
  peval : VF → Ω 0 → ℝ
  peval_nonneg : ∀ (x : VF) (s : Ω 0), 0 ≤ peval x s
  peval_le_supnorm : ∀ (wdn : WeightedDerivSupNorm Ω (inst := inst))
    (x : VF) (k : ℕ) (s : Ω 0), peval x s ≤ wdn.weighted_supnorm k 0 s
