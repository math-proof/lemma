/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/CombinatorialGeometry/RetractionHalfApartments.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Structure.v1.Atlas.Buildings.code.Building.Basic.Part2
public import Lemma.Finset.Any_AndAllS_ImpIsMaximal.IsMaximal.In_Faces.In_Apartments
public import Theorem.Finset.LabelMap.eq.ImageLabelMap.of.EqLabelMap_Head_ImageLabelMap_Head.IsChainAdjacent.Ne.All_EqLabelMap_ImageLabelMap
public import Lemma.List.Any.of.Not.In_A.IsChainA
public import Theorem.Finset.IsMaximalToSimplicialComplex.of.IsMaximal.In_Apartments
public import Lemma.Nat.NotChamberAdjacent
public import Def.v1.Atlas.Buildings.code.Building.Labels
public import Def.v1.Atlas.Buildings.code.Building.Convexity
public import Structure.v1.Atlas.Buildings.code.Building.ApartmentsCoxeter
public import Def.v1.Atlas.Buildings.code.ChamberComplex.CoxeterComplex.Part2
public import Theorem.v1.Atlas.Buildings.code.ChamberComplex.GalleryTypes
public import Def.v1.Atlas.Buildings.code.Building.RetractionDef
public import Def.v1.Atlas.Buildings.code.Building.CombinatorialGeometry.PrescribedGallery.Part2
public import Structure.CombinatorialGeometry.PrescribedGalleryHypotheses.All_Function_Function_All_Any_AndEqHeadOption_Some_AndEqLength_Add_1AndAll_In_Faces_IsChainAdjacent.All_FunctionIn_Faces_Function_FunctionAdjacentS
public import Theorem.Finset.AdjacentToSimplicialComplex.of.Adjacent.In_Faces.In_Faces.In_Apartments
public import Theorem.Finset.GalleryDistToSimplicialComplexToChamberComplex.eq.LengthToCoxeterSystemCoxeterMatrix_Delta
public import Def.v1.Atlas.Buildings.code.Building.CombinatorialGeometry.ThreeChamber
public import Structure.CombinatorialGeometry.ThreeChamberHypotheses.All_Function_Function_Any_And_AndEqLength_AddLengthS_In_Chambers.All_Function_Function_Any_And_EqLength_GalleryDistToSimplicialComplex
public section

open scoped Classical

variable {V : Type*} [DecidableEq V]


namespace CombinatorialGeometry

/-- Configuration of data needed for the half-apartment retraction analysis: two adjacent
chambers $C, C'$, a third chamber $D$, an apartment $A$ containing $C, C'$, two retractions
$\rho, \rho'$ onto $A$ centered at $C, C'$, the two half-apartments $H, H'$ on either side of the
wall, plus the wall reflection $s$. -/
structure RetractionHalfApartmentConfig (b : Building V) where
  C : Finset V
  C' : Finset V
  D : Finset V
  hC : b.toSimplicialComplex.IsMaximal C
  hC' : b.toSimplicialComplex.IsMaximal C'
  hD : b.toSimplicialComplex.IsMaximal D
  hCC' : C ≠ C'
  hCD : C ≠ D
  hC'D : C' ≠ D
  adj : b.toSimplicialComplex.Adjacent C C'
  A : SimplicialComplex V
  hA : A ∈ b.apartmentSystem.apartments
  hCA : C ∈ A.faces
  hC'A : C' ∈ A.faces
  ρ : Finset V → Finset V
  ρ' : Finset V → Finset V
  ρ_maps_to_A : ∀ E, b.toSimplicialComplex.IsMaximal E → ρ E ∈ A.faces
  ρ'_maps_to_A : ∀ E, b.toSimplicialComplex.IsMaximal E → ρ' E ∈ A.faces
  ρ_preserves_dist_C : ∀ E, b.toSimplicialComplex.IsMaximal E →
    galleryDist b.toSimplicialComplex C (ρ E) = galleryDist b.toSimplicialComplex C E
  ρ'_preserves_dist_C' : ∀ E, b.toSimplicialComplex.IsMaximal E →
    galleryDist b.toSimplicialComplex C' (ρ' E) = galleryDist b.toSimplicialComplex C' E
  ρ_diminishes_dist_C' : ∀ E, b.toSimplicialComplex.IsMaximal E →
    galleryDist b.toSimplicialComplex C' (ρ E) ≤ galleryDist b.toSimplicialComplex C' E
  ρ'_diminishes_dist_C : ∀ E, b.toSimplicialComplex.IsMaximal E →
    galleryDist b.toSimplicialComplex C (ρ' E) ≤ galleryDist b.toSimplicialComplex C E
  H : Set (Finset V)
  H' : Set (Finset V)
  hC_in_H : C ∈ H
  hC'_in_H' : C' ∈ H'
  H_char : ∀ E ∈ A.faces, A.IsMaximal E →
    (E ∈ H ↔ galleryDist b.toSimplicialComplex C E < galleryDist b.toSimplicialComplex C' E)
  H'_char : ∀ E ∈ A.faces, A.IsMaximal E →
    (E ∈ H' ↔ galleryDist b.toSimplicialComplex C' E < galleryDist b.toSimplicialComplex C E)
  ρ_maximal : ∀ E, b.toSimplicialComplex.IsMaximal E → A.IsMaximal (ρ E)
  ρ'_maximal : ∀ E, b.toSimplicialComplex.IsMaximal E → A.IsMaximal (ρ' E)
  retraction_agree_on_common_apt :
    (∃ B ∈ b.apartmentSystem.apartments, C ∈ B.faces ∧ C' ∈ B.faces ∧ D ∈ B.faces) →
    ρ D = ρ' D
  adj_A : A.Adjacent C C'
  adj_dist : galleryDist b.toSimplicialComplex C C' = 1
  adj_dist' : galleryDist b.toSimplicialComplex C' C = 1
  adj_triangle : galleryDist b.toSimplicialComplex C' D ≤
    galleryDist b.toSimplicialComplex C D + 1
  adj_triangle' : galleryDist b.toSimplicialComplex C D ≤
    galleryDist b.toSimplicialComplex C' D + 1
  coxeter_dist_ne : ∀ E ∈ A.faces, A.IsMaximal E →
    galleryDist b.toSimplicialComplex C' E ≠ galleryDist b.toSimplicialComplex C E
  s_reflection : Finset V → Finset V
  s_swap_C : s_reflection C = C'
  s_swap_C' : s_reflection C' = C
  s_invol : ∀ E, s_reflection (s_reflection E) = E
  s_swaps_H : ∀ E ∈ H, s_reflection E ∈ H'
  s_reflection_eq_of_equal_dist :
    galleryDist b.toSimplicialComplex C' D = galleryDist b.toSimplicialComplex C D →
    s_reflection (ρ D) = ρ' D

end CombinatorialGeometry
