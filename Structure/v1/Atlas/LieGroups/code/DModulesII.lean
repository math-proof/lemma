/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/DModulesII.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Support
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Def.v1.Atlas.LieGroups.code.DModuleApplications.Part4
public import Structure.HCClassifyingDatum.𝓕.Set𝓕.EqOrbitS.SubgroupK.Eq_StabilizerK_Basepoint.Type.AddCommGroup.ModuleComplex.RepresentationComplex.IsIrreducible.LieSubalgebraComplex𝔤.Function𝔤_Complex.FunctionLieKxFunction.All_Eq_SMulChar_lieKx
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Topology.Irreducible
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Class.v1.Atlas.LieGroups.code.DModulesII
public section

open CategoryTheory


namespace DModulesII

section GEquivariantSheafDef

universe u_sheaf

structure QCohSheafData (k : Type u_sheaf) [Field k] where
  affineIndex : Type u_sheaf
  coordRing : affineIndex → Type u_sheaf
  [instCommRing : ∀ i, CommRing (coordRing i)]
  [instAlgebra : ∀ i, Algebra k (coordRing i)]
  diffOpsRing : affineIndex → Type u_sheaf
  [instDiffRing : ∀ i, Ring (diffOpsRing i)]
  sections : affineIndex → Type u_sheaf
  [instAddCommGroup : ∀ i, AddCommGroup (sections i)]
  [instModule : ∀ i, Module (diffOpsRing i) (sections i)]
  [instModuleK : ∀ i, Module k (sections i)]

attribute [instance] QCohSheafData.instCommRing QCohSheafData.instAlgebra
  QCohSheafData.instDiffRing QCohSheafData.instAddCommGroup QCohSheafData.instModule
  QCohSheafData.instModuleK

structure GEquivariantSheaf (k : Type u_sheaf) [Field k]
    (G : Type u_sheaf) [Group G] where
  sheafData : QCohSheafData k
  [mulAction : MulAction G sheafData.affineIndex]
  phi : (g : G) → (i : sheafData.affineIndex) →
    sheafData.sections i ≃ₗ[k] sheafData.sections (g • i)
  cocycle : ∀ (g h : G) (i : sheafData.affineIndex) (v : sheafData.sections i),
    (mul_smul g h i) ▸ (phi (g * h) i v) =
    phi g (h • i) (phi h i v)
  phi_one : ∀ (i : sheafData.affineIndex) (v : sheafData.sections i),
    (one_smul G i) ▸ (phi 1 i v) = v

end GEquivariantSheafDef


section Equivariant

variable (k : Type*) [Field k]
         (G : Type*) [Group G]
         (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra k 𝔤]
         (D : Type*) [Ring D] [Algebra k D]

structure GEquivQCohSheaf
    (M : Type*) [AddCommGroup M] [Module k M] where
  groupAction : G →* (M ≃ₗ[k] M)

structure WeaklyEquivDModule
    (M : Type*) [AddCommGroup M] [Module k M] [Module D M]
    extends GEquivQCohSheaf k G M where
  groupAction_DLinear : ∀ (g : G) (d : D) (m : M),
    groupAction g (d • m) = d • (groupAction g m)

attribute [local instance 100] LieRing.ofAssociativeRing

structure EquivDModule
    (M : Type*) [AddCommGroup M] [Module k M] [Module D M]
    extends WeaklyEquivDModule k G D M where
  lieToD : 𝔤 →ₗ⁅k⁆ D
  lieAction_phi : 𝔤 →ₗ[k] Module.End k M
  actions_agree : ∀ (x : 𝔤) (v : M), lieAction_phi x v = (lieToD x) • v

end Equivariant
end DModulesII
