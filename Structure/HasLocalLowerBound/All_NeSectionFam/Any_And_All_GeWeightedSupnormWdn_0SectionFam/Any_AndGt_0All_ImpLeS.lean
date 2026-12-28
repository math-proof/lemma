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
@[expose] public section
open DifferentialFormSpace


/-- A section family has a uniform local lower bound: each section is nonzero,
its weighted $C^0$ norm is uniformly bounded below, and there is a uniform
lower bound on $|s_{k,p}(q)|$ when $d(p,q) \le 1/\sqrt{k}$ (the natural
scale-$k$ ball). -/
structure HasLocalLowerBound
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (wdn : WeightedDerivSupNorm Ω (inst := inst))
    (fam : ApproxHolomorphicSectionFamily (inst := inst)) : Prop where
  section_nonzero : ∀ (k : ℕ) (p : VF), fam.section_ k p ≠ 0
  lower_bound_exists : ∃ (c : ℝ), c > 0 ∧
    ∀ (k : ℕ) (p : VF), wdn.weighted_supnorm k 0 (fam.section_ k p) ≥ c
  ball_lower_bound : ∃ (pe : PointwiseEval Ω VF) (md : ManifoldDist VF) (c : ℝ),
    c > 0 ∧
    ∀ (k : ℕ) (p q : VF), md.mdist p q ≤ 1 / Real.sqrt (k : ℝ) →
      c ≤ pe.peval q (fam.section_ k p)
