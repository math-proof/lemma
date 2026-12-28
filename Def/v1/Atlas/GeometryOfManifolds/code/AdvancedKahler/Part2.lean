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
public import Structure.GreenCorrectionInput.HasGreenOperator_L2Dol.Any_AndGt_0And_All_LeL2normL2DelbarDol_Mul_ExpMulNeg_Pow_Div13.All_Any_AndGt_0All_Le_Mul_L2normL2GreenCorrectionGreenOp.Any_AndGt_0And_All_LeL2normL2GreenCorrectionGreenOp_SectionFam.All_EqDelbarDolAdd_GreenCorrectionGreenOp_SectionFam0.LineBundleData.EqLFamSame_bundle_data

@[expose] public section

set_option autoImplicit false

open DifferentialFormSpace


/-- The Green-corrected section family: replaces each $s_{k,p}$ by
$s_{k,p} + G(s_{k,p})$, producing a (genuinely) holomorphic family on the
same line bundle. -/
noncomputable def correctedFamily
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    [IsCompactSymplectic Ω VF]
    (wdn : WeightedDerivSupNorm Ω (inst := inst))
    (l2 : L2NormSpace Ω (inst := inst))
    (dol : DolbeaultOps (inst := inst))
    (fam : ApproxHolomorphicSectionFamily (inst := inst))
    (gci : GreenCorrectionInput wdn l2 dol fam) :
    ApproxHolomorphicSectionFamily (inst := inst) :=
  { L := gci.same_bundle_data,
    section_ := fun k p => fam.section_ k p + gci.greenOp.greenCorrection k (fam.section_ k p) }

