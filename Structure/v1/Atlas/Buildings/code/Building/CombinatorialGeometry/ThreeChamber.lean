/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/CombinatorialGeometry/ThreeChamber.lean -/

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
public section

open scoped Classical

variable {V : Type*} [DecidableEq V]


namespace CombinatorialGeometry

/-- Configuration of three chambers $C, D, E$ in a building, with apartments through each pair. -/
structure ThreeChamberConfig (b : Building V) where
  C : Finset V
  D : Finset V
  E : Finset V
  hC : b.toSimplicialComplex.IsMaximal C
  hD : b.toSimplicialComplex.IsMaximal D
  hE : b.toSimplicialComplex.IsMaximal E
  apt_CD : SimplicialComplex V
  apt_CD_mem : apt_CD ∈ b.apartmentSystem.apartments
  hC_CD : C ∈ apt_CD.faces
  hD_CD : D ∈ apt_CD.faces
  apt_CE : SimplicialComplex V
  apt_CE_mem : apt_CE ∈ b.apartmentSystem.apartments
  hC_CE : C ∈ apt_CE.faces
  hE_CE : E ∈ apt_CE.faces
  apt_DE : SimplicialComplex V
  apt_DE_mem : apt_DE ∈ b.apartmentSystem.apartments
  hD_DE : D ∈ apt_DE.faces
  hE_DE : E ∈ apt_DE.faces

end CombinatorialGeometry
