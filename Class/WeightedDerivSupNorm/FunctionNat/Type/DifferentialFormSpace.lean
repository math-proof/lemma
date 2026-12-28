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
@[expose] public section
open DifferentialFormSpace


/-- A scale-weighted $C^r$ sup-norm on sections: for each scale $k$ and order
$r$, a seminorm $\|s\|_{k,r}$ controlling derivatives up to order $r$ with
weights appropriate to the scale-$k$ geometry (used in Donaldson estimates). -/
class WeightedDerivSupNorm
    (Ω : ℕ → Type*) {VF : Type*} [inst : DifferentialFormSpace Ω VF] where
  weighted_supnorm : (k : ℕ) → (r : ℕ) → Ω 0 → ℝ
  weighted_supnorm_nonneg : ∀ (k r : ℕ) (s : Ω 0), 0 ≤ weighted_supnorm k r s
  weighted_supnorm_add : ∀ (k r : ℕ) (s t : Ω 0),
    weighted_supnorm k r (s + t) ≤ weighted_supnorm k r s + weighted_supnorm k r t
  weighted_supnorm_neg : ∀ (k r : ℕ) (s : Ω 0),
    weighted_supnorm k r (-s) ≤ weighted_supnorm k r s
