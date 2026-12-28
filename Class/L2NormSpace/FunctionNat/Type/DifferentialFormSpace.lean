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
@[expose] public section
open DifferentialFormSpace


/-- An $L^2$-norm structure on differential forms: a seminorm
$\|\cdot\|_{L^2}$ on each $\Omega^p$ satisfying the triangle inequality and
the scaling law $\|r\cdot\alpha\|_{L^2} = |r|\cdot\|\alpha\|_{L^2}$. -/
class L2NormSpace
    (Ω : ℕ → Type*) {VF : Type*} [inst : DifferentialFormSpace Ω VF] where
  l2norm : ∀ {p : ℕ}, Ω p → ℝ
  l2norm_nonneg : ∀ {p : ℕ} (α : Ω p), 0 ≤ l2norm α
  l2norm_add : ∀ {p : ℕ} (α β : Ω p), l2norm (α + β) ≤ l2norm α + l2norm β
  l2norm_smul : ∀ {p : ℕ} (r : ℝ) (α : Ω p), l2norm (r • α) = |r| * l2norm α
