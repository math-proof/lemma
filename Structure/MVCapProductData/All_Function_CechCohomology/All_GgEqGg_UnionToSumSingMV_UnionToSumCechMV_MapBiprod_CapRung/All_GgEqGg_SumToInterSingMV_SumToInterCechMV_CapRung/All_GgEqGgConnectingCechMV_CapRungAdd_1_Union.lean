/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section36.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Structure.CechMVSequence.All_BoxplusCechCohomologyS.All_BoxplusCechCohomologyS.All_CechCohomology.All_ExactHomS.All_ExactHomS.All_ExactHomS
public import Structure.SingularMVSequence.All_BoxplusRelSingularHomologyS.All_BoxplusRelSingularHomologyS.All_RelSingularHomology.All_ExactHomS.All_ExactHomS.All_ExactHomS
@[expose] public section
open CategoryTheory AlgebraicTopology Limits TopologicalSpace MonoidalCategory
open Set FullyRelativeCapProduct


/-- The "cap rung" data connecting a Čech Mayer–Vietoris sequence to a
singular Mayer–Vietoris sequence in the presence of a fixed homology class
`x_union ∈ H_n(X, (A ∪ B)ᶜ)`: cap product maps for each subset
`S ∈ {A, B, A ∪ B, A ∩ B}` and `(p, q)` with `p + q = n`, plus the three
commutative squares expressing Mayer–Vietoris naturality. -/
structure MVCapProductData (R : Type) [CommRing R]
    (X : TopCat.{0}) (A B : Set X) (n : ℕ)
    (x_union : relSingularHomology R X (A ∪ B)ᶜ n)
    (cechMV : CechMVSequence R X A B)
    (singMV : SingularMVSequence R X A B) where
  capRung : ∀ (p q : ℕ) (S : Set X), p + q = n →
    (cechCohomology R X S p ⟶ relSingularHomology R X Sᶜ q)
  comm_sq1 : ∀ (p q : ℕ) (hpq : p + q = n),
    capRung p q (A ∪ B) hpq ≫ singMV.unionToSum q =
      cechMV.unionToSum p ≫
        Limits.biprod.map (capRung p q A hpq) (capRung p q B hpq)
  comm_sq2 : ∀ (p q : ℕ) (hpq : p + q = n),
    Limits.biprod.map (capRung p q A hpq) (capRung p q B hpq) ≫
      singMV.sumToInter q =
      cechMV.sumToInter p ≫ capRung p q (A ∩ B) hpq
  comm_sq3 : ∀ (p q : ℕ) (hpq : p + q = n) (hpq' : (p + 1) + (q - 1) = n),
    cechMV.connecting p ≫ capRung (p + 1) (q - 1) (A ∪ B) hpq' =
      capRung p q (A ∩ B) hpq ≫ singMV.connecting q
