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
public import Theorem.v1.Atlas.GeometryOfManifolds.code.AdvancedKahler.Part3
@[expose] public section
open DifferentialFormSpace


/-- Cutoff-localized Gaussian decay data: the $\bar\partial$ of the cutoff
peak section satisfies $\|\bar\partial s_{k,p}\|_{L^2} \le A_{\sup}\, k^{1/3}
e^{-\lambda_0 k^{1/3}}$. After absorption (via `absorb_poly_into_exp`) this
becomes the exponential bound used in the Donaldson construction. -/
structure CutoffGaussianData
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    [IsCompactSymplectic Ω VF]
    (l2 : L2NormSpace Ω (inst := inst))
    (dol : DolbeaultOps (inst := inst))
    (fam : ApproxHolomorphicSectionFamily (inst := inst)) where
  A_sup : ℝ
  A_sup_pos : A_sup > 0
  lam_0 : ℝ
  lam_0_pos : lam_0 > 0
  l2_delbar_bound : ∀ (k : ℕ) (p : VF),
    l2.l2norm (dol.delbar (fam.section_ k p)) ≤
      A_sup * (k : ℝ) ^ ((1 : ℝ) / 3) * Real.exp (-lam_0 * (k : ℝ) ^ ((1 : ℝ) / 3))
