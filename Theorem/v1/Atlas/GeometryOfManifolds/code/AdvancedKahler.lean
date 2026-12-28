/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AdvancedKahler.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.KahlerManifolds
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.ConnectionsCurvature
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
public import Class.HasGaussianSections.FunctionNat.Type.DifferentialFormSpace.IsCompactSymplectic
public import Structure.WeitzenboeckDecomposition.Function.Function.Nat.All_Eq_Add.All_Eq_Add
public import Class.HasGreenOperator.FunctionNat.Type.DifferentialFormSpace.IsCompactSymplectic.L2NormSpace.DolbeaultOps
set_option autoImplicit false

open DifferentialFormSpace

public section

/-- Helper: from a squared bound $a^2 \le (C/k) b^2$ with $a, b \ge 0$ and
$C/k \ge 0$, conclude the linear bound $a \le \sqrt{C/k}\, b$. -/
theorem l2_bound_from_squared_bound
    {a b C : ℝ} {k : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hCk : 0 ≤ C / (k : ℝ))
    (hsq : a * a ≤ C / (k : ℝ) * (b * b)) :
    a ≤ Real.sqrt (C / (k : ℝ)) * b := by
  have h1 : Real.sqrt (a * a) ≤ Real.sqrt (C / (k : ℝ) * (b * b)) :=
    Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul_self ha] at h1
  rw [Real.sqrt_mul hCk, Real.sqrt_mul_self hb] at h1
  exact h1


