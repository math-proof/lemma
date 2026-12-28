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
@[expose] public section
open DifferentialFormSpace


/-- A distance function on the manifold (representing the Riemannian/Kähler
metric distance), satisfying the standard axioms of a pseudo-metric:
nonnegativity, symmetry, $d(p,p) = 0$, and the triangle inequality. -/
class ManifoldDist
    (VF : Type*) where
  mdist : VF → VF → ℝ
  mdist_nonneg : ∀ (p q : VF), 0 ≤ mdist p q
  mdist_symm : ∀ (p q : VF), mdist p q = mdist q p
  mdist_self : ∀ (p : VF), mdist p p = 0
  mdist_triangle : ∀ (p q r : VF), mdist p r ≤ mdist p q + mdist q r
