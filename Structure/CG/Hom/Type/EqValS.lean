/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GradedVec.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.GradedObject
public import Mathlib.Tactic.Group
public import Def.v1.Atlas.TensorCategories.code.GradedVec
public import Structure.CG.Type
@[expose] public section
open CategoryTheory


universe u v
/-- A morphism `X ⟶ Y` in `Vec_G^ω` exists only when `X.val = Y.val`,
and is the data of a single nonzero scalar `val : A`. -/
structure CG.Hom {G : Type u} {A : Type v} [Monoid G] [CommGroup A]
    {ω : NormalizedGroupCocycle3 G A} (X Y : CG G A ω) : Type v where
  val : A
  eq : X.val = Y.val
