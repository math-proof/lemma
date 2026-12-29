/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/HodgeTheory.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.KahlerManifolds
public import Instance.v1.Atlas.GeometryOfManifolds.code.HodgeTheory
public import Class.HasHodgeData.FunctionNat.Type.DifferentialFormSpace
public import Instance.HasHodgeData.Type.VF

@[expose] public section

set_option autoImplicit false

open DifferentialFormSpace


/-- The Hodge star operator extracted from the codifferential data on a compact oriented
Riemannian manifold. -/
noncomputable def IsCompactOrientedRiemannian.hodgeStar
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    [hR : IsCompactOrientedRiemannian Ω VF] : @HodgeStar Ω VF inst :=
  hR.cod.hodge


