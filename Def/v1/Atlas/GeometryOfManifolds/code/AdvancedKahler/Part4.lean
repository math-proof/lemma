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
public import Def.v1.Atlas.GeometryOfManifolds.code.AdvancedKahler.Part3
public import Structure.GaussianPeakData.LineBundleData.FunctionNatFunctionVF.PointwiseEval_VF.ManifoldDistVF.WeightedDerivSupNorm.L2NormSpace.All_Any_AndGt_0All_LeWeightedSupnormWdn.All_Any_EqDelbar_Section.Any_AndGt_0All_LeL2normL2Delbar_Section.All_ImpNeS.Any_AndGt_0And_All_Le_MulMul_Add1_ExpMul_SquareMdistMd.Any_AndGt_0All_ImpLeS
public import Class.HasGaussianPeakData.FunctionNat.Type.DifferentialFormSpace.IsCompactSymplectic.SymplecticManifold.AlmostComplexStr.IsCompatibleACS
public import Class.HasWeitzenbockDecomp.FunctionNat.Type.DifferentialFormSpace.IsCompactSymplectic.L2NormSpace.DolbeaultOps

@[expose] public section

set_option autoImplicit false

open DifferentialFormSpace


/-- Forget the uniform Weitzenböck constant: a `HasWeitzenbockDecomp` instance
yields a `HasGreenOperator` instance. -/
noncomputable def HasWeitzenbockDecomp.toHasGreenOperator
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    [IsCompactSymplectic Ω VF]
    (l2 : L2NormSpace Ω (inst := inst))
    (dol : DolbeaultOps (inst := inst))
    [wb : HasWeitzenbockDecomp Ω l2 dol] :
    HasGreenOperator Ω l2 dol where
  greenCorrection := wb.greenCorrection
  green_holomorphic := wb.green_holomorphic
  green_l2_sq_bound := wb.green_l2_sq_bound


/-- Convenience alias: the Green operator obtained from `HasWeitzenbockDecomp`. -/
noncomputable def weitzenbock_green_operator_axiom
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    [IsCompactSymplectic Ω VF]
    (l2 : L2NormSpace Ω (inst := inst))
    (dol : DolbeaultOps (inst := inst))
    [wb : HasWeitzenbockDecomp Ω l2 dol] :
    HasGreenOperator Ω l2 dol :=
  HasWeitzenbockDecomp.toHasGreenOperator l2 dol

/-- The uniform Weitzenböck constant $c_G$ extracted from a
`HasWeitzenbockDecomp` instance. -/
noncomputable def weitzenbock_uniform_constant_axiom
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    [IsCompactSymplectic Ω VF]
    (l2 : L2NormSpace Ω (inst := inst))
    (dol : DolbeaultOps (inst := inst))
    [wb : HasWeitzenbockDecomp Ω l2 dol] : ℝ :=
  wb.c_G

