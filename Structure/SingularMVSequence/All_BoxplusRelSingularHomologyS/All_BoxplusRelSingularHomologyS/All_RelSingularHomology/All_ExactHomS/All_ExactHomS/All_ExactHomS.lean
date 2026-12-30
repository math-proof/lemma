/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section36.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section36.Part3
@[expose] public section
open CategoryTheory AlgebraicTopology Limits TopologicalSpace MonoidalCategory
open Set FullyRelativeCapProduct


/-- Abstract data of a Mayer–Vietoris long exact sequence in relative singular
homology for the cover `A, B` of `A ∪ B` (taken in the complements): a
union-to-sum map, a sum-to-intersection map, a degree-lowering connecting
morphism, and the three exactness conditions. -/
structure SingularMVSequence (R : Type) [CommRing R]
    (X : TopCat.{0}) (A B : Set X) where
  unionToSum : ∀ q : ℕ,
    (relSingularHomology R X (A ∪ B)ᶜ q ⟶
      relSingularHomology R X Aᶜ q ⊞ relSingularHomology R X Bᶜ q)
  sumToInter : ∀ q : ℕ,
    (relSingularHomology R X Aᶜ q ⊞ relSingularHomology R X Bᶜ q ⟶
      relSingularHomology R X (A ∩ B)ᶜ q)
  connecting : ∀ q : ℕ,
    (relSingularHomology R X (A ∩ B)ᶜ q ⟶ relSingularHomology R X (A ∪ B)ᶜ (q - 1))
  exact_sum : ∀ q : ℕ, Function.Exact
    (unionToSum q).hom (sumToInter q).hom
  exact_inter : ∀ q : ℕ, Function.Exact
    (sumToInter q).hom (connecting q).hom
  exact_union : ∀ q : ℕ, Function.Exact
    (connecting q).hom (unionToSum (q - 1)).hom
