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
public import Def.v1.Atlas.Buildings.code.Building.CombinatorialGeometry.ThreeChamber
@[expose] public section
open scoped Classical


namespace CombinatorialGeometry

variable {V : Type*} [DecidableEq V]
/-- Hypotheses underlying the three-chamber argument: concatenability of galleries and existence of
a minimal gallery between any two maximal chambers. -/
structure ThreeChamberHypotheses (b : Building V) where
  gallery_concat :
    ∀ (C₁ C₂ C₃ : Finset V)
      (g₁ g₂ : Gallery b.toSimplicialComplex),
      g₁.Connects C₁ C₂ → g₂.Connects C₂ C₃ →
      ∃ g₃ : Gallery b.toSimplicialComplex,
        g₃.Connects C₁ C₃ ∧
        g₃.length = g₁.length + g₂.length ∧
        C₂ ∈ g₃.chambers
  minimal_gallery_exists :
    ∀ (C D : Finset V),
      b.toSimplicialComplex.IsMaximal C →
      b.toSimplicialComplex.IsMaximal D →
      ∃ g : Gallery b.toSimplicialComplex,
        g.Connects C D ∧ g.length = galleryDist b.toSimplicialComplex C D

end CombinatorialGeometry
