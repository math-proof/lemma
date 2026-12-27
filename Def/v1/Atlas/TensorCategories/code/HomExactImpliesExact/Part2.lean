/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/HomExactImpliesExact.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Class.v1.Atlas.TensorCategories.code.ModuleFunctorDefs
public import Theorem.Category.Atlas.v1.TensorCategories.code.ModuleFunctorDefs
public import Abbrev.v1.Atlas.TensorCategories.code.HomExactImpliesExact

@[expose] public section

set_option maxHeartbeats 800000

universe v₁ v₂ v₃ u₁ u₂ u₃


namespace CategoryTheory

open Category MonoidalCategory LeftModCat Limits

/-- Builds internal-Hom data exact in the second variable assuming all module functors out of
`M₁` are exact. -/
noncomputable def internalHomExactInSecondVar_of_allFunctorsExact
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {M₁ : Type u₂} [Category.{v₂} M₁] [LeftModuleCategory C M₁]
    {M₂ : Type u₃} [Category.{v₃} M₂] [LeftModuleCategory C M₂]
    [NonzeroModuleCategory M₂]
    (h : ∀ (F : ModuleFunctor C M₁ M₂), ModuleFunctorIsExact F) :
    InternalHomExactInSecondVar C M₁ := by
  -- Atlas leaves internal-Hom existence and preservation of monos and epis open.
  sorry

/-- Proposition 2.10.7(2): If every module functor from `M₁` to some nonzero `M₂` is exact,
then `M₁` is an exact module category over `C`. -/
@[reducible] noncomputable def prop_2_10_7_all_functors_exact_implies_exact
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {M₁ : Type u₂} [Category.{v₂} M₁] [LeftModuleCategory C M₁]
    {M₂ : Type u₃} [Category.{v₃} M₂] [LeftModuleCategory C M₂]
    [NonzeroModuleCategory M₂]
    (h : ∀ (F : ModuleFunctor C M₁ M₂), ModuleFunctorIsExact F) :
    ExactModuleCategory C M₁ :=
  let hIHom := internalHomExactInSecondVar_of_allFunctorsExact h
  prop_2_10_7_hom_exact_implies_exact hIHom

/-- Restatement of Proposition 2.10.7(2) as an alias of
`prop_2_10_7_all_functors_exact_implies_exact`. -/
@[reducible] noncomputable def proposition_2_10_7_part2
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {M₁ : Type u₂} [Category.{v₂} M₁] [LeftModuleCategory C M₁]
    {M₂ : Type u₃} [Category.{v₃} M₂] [LeftModuleCategory C M₂]
    [NonzeroModuleCategory M₂]
    (h : ∀ (F : ModuleFunctor C M₁ M₂), ModuleFunctorIsExact F) :
    ExactModuleCategory C M₁ :=
  prop_2_10_7_all_functors_exact_implies_exact h

/-- Proposition 2.10.7: combined statement, defaulting to the first part. -/
@[reducible] noncomputable def proposition_2_10_7
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {M : Type u₂} [Category.{v₂} M]
    [LeftModuleCategory C M]
    (h : InternalHomExactInSecondVar C M) :
    ExactModuleCategory C M :=
  proposition_2_10_7_part1 h

end CategoryTheory
