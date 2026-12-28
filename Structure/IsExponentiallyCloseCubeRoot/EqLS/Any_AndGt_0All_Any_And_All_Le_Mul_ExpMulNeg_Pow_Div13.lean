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
public import Theorem.v1.Atlas.GeometryOfManifolds.code.AdvancedKahler
public import Structure.HasGaussianDecayOfDelbar.Any_AndGt_0And_All_LeL2normL2DelbarDol_Mul_ExpMulNeg_Pow_Div13
public import Structure.HasCauchyEstimates.All_Any_And_All_ImpEqDelbarDol_0LeWeightedSupnormWdn
public import Structure.IsQuantUniformlyBounded.All_Any_AndGt_0All_LeWeightedSupnormWdn
public import Structure.IsQuantApproxHolomorphic.All_Any_EqDelbar_SectionFam.Any_AndGt_0All_LeL2normL2Delbar_SectionFam
public import Structure.IsQuantUniformlyConcentrated.All_ImpNeS.All_Any_AndGt_0All_LeWeightedSupnormWdn.Any_AndGt_0And_All_Le_MulMul_Add1_ExpMul_SquareMdist
public import Structure.IsExponentiallyClose.EqLS.Any_AndGt_0All_Any_And_All_LeWeightedSupnormWdn
@[expose] public section
open DifferentialFormSpace


/-- Cube-root version of exponential closeness: the decay rate is
$e^{-\lambda k^{1/3}}$ instead of $e^{-\lambda k}$, which is the
natural rate provided by Donaldson's argument. -/
structure IsExponentiallyCloseCubeRoot
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (wdn : WeightedDerivSupNorm Ω (inst := inst))
    (fam fam' : ApproxHolomorphicSectionFamily (inst := inst)) : Prop where
  same_bundle : fam.L = fam'.L
  exp_close_all_derivs : ∃ (lam : ℝ), lam > 0 ∧
    ∀ (r : ℕ), ∃ (C_r : ℝ), C_r > 0 ∧
      ∀ (k : ℕ) (p : VF),
        wdn.weighted_supnorm k r (fam.section_ k p - fam'.section_ k p) ≤
          C_r * Real.exp (-lam * (k : ℝ) ^ ((1 : ℝ) / 3))
