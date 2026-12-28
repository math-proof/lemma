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
@[expose] public section
open DifferentialFormSpace


/-- Quantitative form of approximate holomorphicity: $\bar\partial$ of each
section is exact and its $L^2$-norm satisfies the explicit $C/\sqrt{k}$ decay
bound. -/
structure IsQuantApproxHolomorphic
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (wdn : WeightedDerivSupNorm Ω (inst := inst))
    (l2 : L2NormSpace Ω (inst := inst))
    (fam : ApproxHolomorphicSectionFamily (inst := inst)) : Prop where
  delbar_exact : ∀ (dol : DolbeaultOps (inst := inst)) (k : ℕ) (p : VF),
    ∃ (β : Ω 0), dol.delbar (fam.section_ k p) = inst.d β
  delbar_l2_bound : ∃ (C : ℝ), C > 0 ∧
    ∀ (dol : DolbeaultOps (inst := inst)) (k : ℕ) (p : VF),
      l2.l2norm (dol.delbar (fam.section_ k p)) ≤
        C / Real.sqrt (k : ℝ)
