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
public import Def.v1.Atlas.GeometryOfManifolds.code.AdvancedKahler.Part2
public import Structure.HasHolomorphicCorrection.ApproxHolomorphicSectionFamily.IsHolomorphicFamilyDolCorrected_family.IsExponentiallyCloseCubeRootWdnFamCorrected_family
public import Class.HasPDEInfrastructure.FunctionNat.Type.DifferentialFormSpace.IsCompactSymplectic
@[expose] public section
open DifferentialFormSpace


/-- A uniform-in-norm constant $c_G > 0$ such that for every $k \ne 0$ and
$s \in \Omega^0$, $\|G(s)\|_{L^2}^2 \le (c_G/k)\, \|\bar\partial s\|_{L^2}^2$.
This expresses the spectral gap of $\bar\square$ uniformly across $L^k$. -/
structure UniformGreenL2Bound
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    [IsCompactSymplectic Ω VF]
    (greenOp : ∀ (l2 : L2NormSpace Ω (inst := inst)) (dol : DolbeaultOps (inst := inst)),
      HasGreenOperator Ω l2 dol)
    (l2 : L2NormSpace Ω (inst := inst))
    (dol : DolbeaultOps (inst := inst)) where
  c_G : ℝ
  c_G_pos : c_G > 0
  uniform_bound : ∀ (k : ℕ) (hk : k ≠ 0) (s : Ω 0),
    l2.l2norm ((greenOp l2 dol).greenCorrection k s) *
      l2.l2norm ((greenOp l2 dol).greenCorrection k s) ≤
      c_G / (k : ℝ) * (l2.l2norm (dol.delbar s) * l2.l2norm (dol.delbar s))
