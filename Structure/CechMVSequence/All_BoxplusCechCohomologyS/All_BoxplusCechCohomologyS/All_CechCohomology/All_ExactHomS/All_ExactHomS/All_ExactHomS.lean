/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section36.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Theorem.v1.Atlas.AlgebraicTopologyI.code.Section34.Part3
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section34
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section36.Part13
public import Structure.MayerVietorisLadder.All_BoxplusCechCohomologyS.All_BoxplusCechCohomologyS.All_CechCohomology.All_BoxplusRelSingularHomologyS.All_BoxplusRelSingularHomologyS.All_RelSingularHomology.All_Function_CechCohomology.All_ExactHomS.All_ExactHomS.All_ExactHomS.All_ExactHomS.All_ExactHomS.All_ExactHomS.All_GgEqGg_BotUnionToSum_TopUnionToSum_MapBiprod_CapRung.All_GgEqGg_BotSumToInter_TopSumToInter_CapRung.All_GgEqGgTopConnecting_CapRungAdd_1_Union
@[expose] public section
open CategoryTheory AlgebraicTopology Limits TopologicalSpace MonoidalCategory
open Set FullyRelativeCapProduct


/-- Abstract data of a Mayer–Vietoris long exact sequence in Čech cohomology
for the cover `A, B` of `A ∪ B`: a union-to-sum map, a sum-to-intersection
map, a degree-raising connecting morphism, and the three exactness conditions
making the resulting sequence long exact. -/
structure CechMVSequence (R : Type) [CommRing R]
    (X : TopCat.{0}) (A B : Set X) where
  unionToSum : ∀ p : ℕ,
    (cechCohomology R X (A ∪ B) p ⟶
      cechCohomology R X A p ⊞ cechCohomology R X B p)
  sumToInter : ∀ p : ℕ,
    (cechCohomology R X A p ⊞ cechCohomology R X B p ⟶
      cechCohomology R X (A ∩ B) p)
  connecting : ∀ p : ℕ,
    (cechCohomology R X (A ∩ B) p ⟶ cechCohomology R X (A ∪ B) (p + 1))
  exact_sum : ∀ p : ℕ, Function.Exact
    (unionToSum p).hom (sumToInter p).hom
  exact_inter : ∀ p : ℕ, Function.Exact
    (sumToInter p).hom (connecting p).hom
  exact_union : ∀ p : ℕ, Function.Exact
    (connecting p).hom (unionToSum (p + 1)).hom
