/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section26.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section26.Part8
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section26
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Topology.Category.TopCat.Limits.Products
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
open CategoryTheory AlgebraicTopology Limits


public section
noncomputable section

open SingularCohomology

open CategoryTheory AlgebraicTopology Limits AlgebraicTopologyI MonoidalCategory
open scoped TensorProduct
open SingularCohomology


/-- The homology cross product in a fixed bidegree:
$H_p(X) \otimes_R H_q(Y) \to H_{p+q}(X \times Y)$. -/
noncomputable def homologyCrossProductDeg
    (R : Type) [CommRing R]
    (X Y : TopCat.{0}) (p q : ℕ) :
    singularHomologyModule R X p ⊗
    singularHomologyModule R Y q ⟶
    singularHomologyModule R (TopCat.of (X × Y)) (p + q) := by sorry

namespace SingularCohomology
/-- The Leibniz rule for the cup product on cochains:
$d(f \cup g) = df \cup g + (-1)^p f \cup dg$. -/
private def awCochainPairingHom_leibniz
    (R : Type) [CommRing R] (Z : TopCat.{0}) (p q : ℕ) :
    awCochainPairingHom R Z p q ≫
      (singularCochainComplex R Z (ModuleCat.of R R)).d (p + q) (p + q + 1) =
    tensorHom ((singularCochainComplex R Z (ModuleCat.of R R)).d p (p + 1))
      (𝟙 ((singularCochainComplex R Z (ModuleCat.of R R)).X q)) ≫
      awCochainPairingHom R Z (p + 1) q ≫
      ((singularCochainComplex R Z (ModuleCat.of R R)).XIsoOfEq
        (Nat.add_right_comm p 1 q)).hom +
    ((-1 : ℤ) ^ p) •
      (tensorHom (𝟙 ((singularCochainComplex R Z (ModuleCat.of R R)).X p))
        ((singularCochainComplex R Z (ModuleCat.of R R)).d q (q + 1)) ≫
      awCochainPairingHom R Z p (q + 1)) := by sorry


/-- The cup product of two cocycles is a cocycle, by the Leibniz rule. -/
private def awCup_cocycle_comp_d
    (R : Type) [CommRing R] (Z : TopCat.{0}) (p q : ℕ) :
    let K := singularCochainComplex R Z (ModuleCat.of R R)
    tensorHom (K.iCycles p) (K.iCycles q) ≫
      awCochainPairingHom R Z p q ≫ K.d (p + q) (p + q + 1) = 0 := by
  intro K

  change tensorHom ((singularCochainComplex R Z (ModuleCat.of R R)).iCycles p)
      ((singularCochainComplex R Z (ModuleCat.of R R)).iCycles q) ≫
    awCochainPairingHom R Z p q ≫
    (singularCochainComplex R Z (ModuleCat.of R R)).d (p + q) (p + q + 1) = 0
  rw [awCochainPairingHom_leibniz]
  simp only [Preadditive.comp_add, Preadditive.comp_zsmul,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    HomologicalComplex.iCycles_d, Category.comp_id, Category.id_comp,
    MonoidalPreadditive.zero_tensor, MonoidalPreadditive.tensor_zero,
    zero_comp, comp_zero, zero_add, add_zero, smul_zero]


/-- The Alexander–Whitney cup pairing on cochains descends through the
tensor product of cohomology projections: the kernel of the tensored projection
is annihilated by the map to `H^{p+q}`. -/
private def awCup_factors_through_homology
    (R : Type) [CommRing R] (Z : TopCat.{0}) (p q : ℕ) :
    let K := singularCochainComplex R Z (ModuleCat.of R R)
    let cupToH := K.liftCycles
        (tensorHom (K.iCycles p) (K.iCycles q) ≫ awCochainPairingHom R Z p q)
        (p + q + 1) (CochainComplex.next ℕ (p + q)) (awCup_cocycle_comp_d R Z p q) ≫
      K.homologyπ (p + q)
    kernel.ι (tensorHom (K.homologyπ p) (K.homologyπ q)) ≫ cupToH = 0 := by sorry

/-- The Alexander–Whitney cup pairing on cohomology
`H^p(Z) ⊗ H^q(Z) → H^{p+q}(Z)`, obtained by descending the cochain-level
pairing through the epimorphism `H^p ⊗ H^q ↠ (H^p ⊗ H^q)`. -/
def awCupPairing
    (R : Type) [CommRing R] (Z : TopCat.{0}) (p q : ℕ) :
    singularCohomology R Z (ModuleCat.of R R) p ⊗
    singularCohomology R Z (ModuleCat.of R R) q ⟶
    singularCohomology R Z (ModuleCat.of R R) (p + q) :=
  let K := singularCochainComplex R Z (ModuleCat.of R R)
  let cupToH := K.liftCycles
      (tensorHom (K.iCycles p) (K.iCycles q) ≫ awCochainPairingHom R Z p q)
      (p + q + 1) (CochainComplex.next ℕ (p + q)) (awCup_cocycle_comp_d R Z p q) ≫
    K.homologyπ (p + q)
  haveI : Epi (tensorHom (K.homologyπ p) (K.homologyπ q)) :=
    (ModuleCat.epi_iff_surjective _).mpr
      (TensorProduct.map_surjective
        ((ModuleCat.epi_iff_surjective _).mp inferInstance)
        ((ModuleCat.epi_iff_surjective _).mp inferInstance))
  Abelian.epiDesc (tensorHom (K.homologyπ p) (K.homologyπ q))
    cupToH (awCup_factors_through_homology R Z p q)

/-- The cohomology cross product
`H^p(X) ⊗ H^q(Y) → H^{p+q}(X × Y)`, obtained by pulling back along the
two projections and applying the Alexander–Whitney cup pairing on `X × Y`. -/
def cohomologyCrossProduct
    (R : Type) [CommRing R]
    (X Y : TopCat.{0}) (p q : ℕ) :

    singularCohomology R X (ModuleCat.of R R) p ⊗
    singularCohomology R Y (ModuleCat.of R R) q ⟶
    singularCohomology R (X ⨯ Y) (ModuleCat.of R R) (p + q) :=
  tensorHom (singularCohomologyMap R (prod.fst (X := X) (Y := Y)) p)
    (singularCohomologyMap R (prod.snd (X := X) (Y := Y)) q) ≫
  awCupPairing R (X ⨯ Y) p q

/-- The cup product `H^p(X) ⊗ H^q(X) → H^{p+q}(X)` (Definition 28.2),
obtained from the cohomology cross product by pulling back along the
diagonal `X → X × X`. -/
def cupProduct
    (R : Type) [CommRing R]
    (X : TopCat.{0}) (p q : ℕ) :
    singularCohomology R X (ModuleCat.of R R) p ⊗
    singularCohomology R X (ModuleCat.of R R) q ⟶
    singularCohomology R X (ModuleCat.of R R) (p + q) :=
  cohomologyCrossProduct R X X p q ≫ singularCohomologyMap R (Limits.diag X) (p + q)

end SingularCohomology
end
