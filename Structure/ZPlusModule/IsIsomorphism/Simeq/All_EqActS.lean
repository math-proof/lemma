/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/ZPlusModules.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Def.v1.Atlas.TensorCategories.code.ZPlusModules.Part3
public import Structure.ZPlusModule.ZPlusModuleHom.Function_Function_Nat.All_EqSumS_Mul
@[expose] public section


namespace ZPlusModule

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {R : ZPlusRing ι} {κ : Type*} [DecidableEq κ] [Fintype κ]
section
variable (M : ZPlusModule R κ)
/-- An isomorphism between two `ℤ_+`-modules: a bijection of basis sets `κ₁ ≃ κ₂`
that intertwines the two actions of `R`. -/
structure IsIsomorphism {κ₁ κ₂ : Type*} [DecidableEq κ₁] [Fintype κ₁]
    [DecidableEq κ₂] [Fintype κ₂]
    (M₁ : ZPlusModule R κ₁) (M₂ : ZPlusModule R κ₂) where
  equiv : κ₁ ≃ κ₂
  compat : ∀ (i : ι) (l k : κ₁), M₁.act i l k = M₂.act i (equiv l) (equiv k)
end

end ZPlusModule
