/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/EllipticParametrix.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Def.v1.Atlas.GeometryOfManifolds.code.EllipticParametrix.Part2
public import Structure.IsSmoothingOperator.All_Any_AndGt_0All_LeSobolevNormAdd_1_Mul_SobolevNorm

@[expose] public section

open ContinuousLinearMap Finset Manifold


/-- Pointwise principal symbol $\sigma_k(L)(x, \xi) = \sum_{|\alpha| = k} \xi^\alpha A_\alpha(x)$
of an operator on a manifold $M$ at point $x$ and cotangent vector $\xi$. -/
noncomputable def principalSymbolAt {n : ℕ} {k : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : Type*}
    (A : M → MultiIndex n → (E →L[ℝ] F)) (x : M) (ξ : Fin n → ℝ) : E →L[ℝ] F :=
  ∑ α ∈ multiIndicesOfDegree n k, (multiIndexMonomial α ξ) • (A x α)


