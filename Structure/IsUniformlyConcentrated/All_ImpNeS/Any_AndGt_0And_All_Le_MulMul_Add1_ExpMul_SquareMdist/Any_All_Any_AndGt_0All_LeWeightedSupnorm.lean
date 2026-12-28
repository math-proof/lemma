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
@[expose] public section
open DifferentialFormSpace


/-- A section family is uniformly concentrated: distinct base points give
distinct sections, the sections exhibit Gaussian decay
$|s_{k,p}(x)| \lesssim (1 + \sqrt{k}\,d(p,x))^N e^{-\lambda k\, d(p,x)^2}$
away from $p$, and derivative norms are uniformly bounded. -/
structure IsUniformlyConcentrated
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (fam : ApproxHolomorphicSectionFamily (inst := inst)) : Prop where
  concentrated : ∀ (k : ℕ) (p q : VF), p ≠ q → fam.section_ k p ≠ fam.section_ k q
  gaussian_decay : ∃ (pe : PointwiseEval Ω VF) (md : ManifoldDist VF)
      (C_gd lam : ℝ) (N : ℕ),
    C_gd > 0 ∧ lam > 0 ∧
    ∀ (k : ℕ) (p x : VF),
      pe.peval x (fam.section_ k p) ≤
        C_gd * (1 + (Real.sqrt (↑k) * md.mdist p x) ^ N) *
          Real.exp (-lam * (k : ℝ) * md.mdist p x ^ 2)
  deriv_norm_bounded : ∃ (wdn : WeightedDerivSupNorm Ω (inst := inst)),
    ∀ (r : ℕ), ∃ (C_r : ℝ), C_r > 0 ∧
      ∀ (k : ℕ) (p : VF), wdn.weighted_supnorm k r (fam.section_ k p) ≤ C_r
