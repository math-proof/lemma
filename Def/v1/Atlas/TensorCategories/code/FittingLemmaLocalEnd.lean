/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FittingLemmaLocalEnd.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Endomorphism
public import Instance.v1.Atlas.TensorCategories.code.FittingLemmaLocalEnd

@[expose] public section

set_option maxHeartbeats 800000

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe v u w


namespace CategoryTheory

section EndRingStructure

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Post-composition by a fixed endomorphism `g : End P`, viewed as a `k`-linear
endomorphism of the `k`-vector space `End P`. -/
def postCompEndMap {P : C} (g : End P) : Module.End k (End P) where
  toFun h := End.of (h.asHom ≫ g.asHom)
  map_add' h₁ h₂ := congrArg End.of (Preadditive.add_comp P P P h₁.asHom h₂.asHom g.asHom)
  map_smul' r h := by
    simp only [RingHom.id_apply]
    exact congrArg End.of (Linear.smul_comp P P P r h.asHom g.asHom)

end EndRingStructure
end CategoryTheory
