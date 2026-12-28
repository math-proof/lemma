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
@[expose] public section
open DifferentialFormSpace


/-- A section family is uniformly bounded if its derivatives in every weighted
$C^r$ norm are bounded uniformly in $k$ and $p$. -/
structure IsUniformlyBounded
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (fam : ApproxHolomorphicSectionFamily (inst := inst)) : Prop where
  deriv_bounded : ∃ (wdn : WeightedDerivSupNorm Ω (inst := inst)),
    ∀ (r : ℕ), ∃ (C_r : ℝ), C_r > 0 ∧
      ∀ (k : ℕ) (p : VF), wdn.weighted_supnorm k r (fam.section_ k p) ≤ C_r
