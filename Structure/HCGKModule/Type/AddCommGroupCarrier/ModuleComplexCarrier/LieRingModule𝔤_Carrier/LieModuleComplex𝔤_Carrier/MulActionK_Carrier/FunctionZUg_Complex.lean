/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/DModuleApplications.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Class.v1.Atlas.LieGroups.code.DModuleApplications
@[expose] public section


structure HCGKModule (D : HarishChandraData) where
  carrier : Type*
  [addCommGroup : AddCommGroup carrier]
  [module : Module ℂ carrier]
  [lieRingModule : LieRingModule D.𝔤 carrier]
  [lieModule : LieModule ℂ D.𝔤 carrier]
  [mulAction : MulAction D.K carrier]
  χ : D.Z_Ug →ₐ[ℂ] ℂ
