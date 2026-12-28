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
public import Structure.v1.Atlas.Buildings.code.Building.CombinatorialGeometry.ThreeChamber
public import Def.v1.Atlas.Buildings.code.Building.CombinatorialGeometry.ThreeChamber
public import Theorem.Finset.Eq.In_H.of.GtGalleryDist
public import Theorem.Finset.GalleryDistToSimplicialComplexToChamberComplex.eq.LengthToCoxeterSystemCoxeterMatrix_Delta
public import Structure.CombinatorialGeometry.ThreeChamberHypotheses.All_Function_Function_Any_And_AndEqLength_AddLengthS_In_Chambers.All_Function_Function_Any_And_EqLength_GalleryDistToSimplicialComplex
public import Structure.v1.Atlas.Buildings.code.Building.CombinatorialGeometry.GateConvex
public import Structure.v1.Atlas.Buildings.code.Building.CombinatorialGeometry.RetractionHalfApartments
open scoped Classical
public section


/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/CombinatorialGeometry.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

namespace CombinatorialGeometry

/-- Retractions centered at adjacent chambers agree or differ by the wall reflection,
with the two images in opposite half-apartments. -/
theorem retraction_dichotomy
  [DecidableEq V]
  (b : Building V)
  (cfg : RetractionHalfApartmentConfig b) :
  cfg.ρ cfg.D = cfg.ρ' cfg.D ∨
  (cfg.ρ cfg.D = cfg.s_reflection (cfg.ρ' cfg.D) ∧
    cfg.ρ cfg.D ∈ cfg.H' ∧ cfg.ρ' cfg.D ∈ cfg.H) := by
  rcases Nat.lt_trichotomy
    (galleryDist b.toSimplicialComplex cfg.C' cfg.D)
    (galleryDist b.toSimplicialComplex cfg.C cfg.D) with h | h | h
  · exact Or.inl (retraction_case_closer (cfg := cfg) h).1
  ·
    obtain ⟨h₁, h₂, h₃⟩ := retraction_case_equal (cfg := cfg) h
    exact Or.inr ⟨by rw [← h₃, cfg.s_invol], h₁, h₂⟩
  · exact Or.inl (retraction_case_further (cfg := cfg) h).1

end CombinatorialGeometry
