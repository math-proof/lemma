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
public import Structure.IsExponentiallyCloseCubeRoot.EqLS.Any_AndGt_0All_Any_And_All_Le_Mul_ExpMulNeg_Pow_Div13
public import Structure.HasLocalLowerBound.All_NeSectionFam.Any_And_All_GeWeightedSupnormWdn_0SectionFam.Any_AndGt_0All_ImpLeS
@[expose] public section
open DifferentialFormSpace


/-- Hodge orthogonality / harmonic projection: on a compact Kähler manifold,
the Green correction $G(s)$ produced by `kahler_curvature_lower_bound` makes
$s + G(s)$ holomorphic for every $s \in \Omega^0$ and every $k \ne 0$. -/
structure GreenCorrectionInput
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    [IsCompactSymplectic Ω VF]
    (wdn : WeightedDerivSupNorm Ω (inst := inst))
    (l2 : L2NormSpace Ω (inst := inst))
    (dol : DolbeaultOps (inst := inst))
    (fam : ApproxHolomorphicSectionFamily (inst := inst)) where
  greenOp : HasGreenOperator Ω l2 dol
  gaussian_decay : ∃ (C_g : ℝ) (lam : ℝ), C_g > 0 ∧ lam > 0 ∧
    ∀ (k : ℕ) (p : VF),
      l2.l2norm (dol.delbar (fam.section_ k p)) ≤
        C_g * Real.exp (-lam * (k : ℝ) ^ ((1 : ℝ) / 3))
  cauchy_estimates : ∀ (r : ℕ), ∃ (C_r : ℝ), C_r > 0 ∧
    ∀ (k : ℕ) (s : Ω 0),
      wdn.weighted_supnorm k r (greenOp.greenCorrection k s) ≤
        C_r * l2.l2norm (greenOp.greenCorrection k s)
  correction_l2_exp_bound : ∃ (C_l2 : ℝ) (lam_l2 : ℝ), C_l2 > 0 ∧ lam_l2 > 0 ∧
    ∀ (k : ℕ) (p : VF),
      l2.l2norm (greenOp.greenCorrection k (fam.section_ k p)) ≤
        C_l2 * Real.exp (-lam_l2 * (k : ℝ) ^ ((1 : ℝ) / 3))
  hol_at_zero : ∀ (p : VF),
    dol.delbar (fam.section_ 0 p + greenOp.greenCorrection 0 (fam.section_ 0 p)) = 0

  same_bundle_data : LineBundleData (inst := inst)
  corrected_bundle_eq : fam.L = same_bundle_data
