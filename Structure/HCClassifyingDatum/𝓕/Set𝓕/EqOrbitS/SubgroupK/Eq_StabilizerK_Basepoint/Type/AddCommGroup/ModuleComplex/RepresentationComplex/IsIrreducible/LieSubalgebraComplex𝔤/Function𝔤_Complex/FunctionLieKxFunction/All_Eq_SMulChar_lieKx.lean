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
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Def.v1.Atlas.LieGroups.code.DModuleApplications.Part4
@[expose] public section


structure HCClassifyingDatum (D : HarishChandraData) where
  basepoint : D.𝓕
  orbit : Set D.𝓕
  orbit_eq : orbit = MulAction.orbit D.K basepoint
  K_x : Subgroup D.K
  K_x_eq : K_x = MulAction.stabilizer D.K basepoint
  V : Type*
  [addCommGroupV : AddCommGroup V]
  [moduleV : Module ℂ V]
  stabRep : Representation ℂ K_x V
  V_irreducible : stabRep.IsIrreducible
  lieKx : LieSubalgebra ℂ D.𝔤
  char_lieKx : D.𝔤 →ₗ[ℂ] ℂ
  lieKx_action : lieKx →ₗ[ℂ] (V →ₗ[ℂ] V)
  char_lieKx_acts : ∀ (X : lieKx) (v : V), lieKx_action X v = char_lieKx (X : D.𝔤) • v
