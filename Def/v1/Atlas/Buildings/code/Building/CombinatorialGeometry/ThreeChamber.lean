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
public import Structure.v1.Atlas.Buildings.code.Building.CombinatorialGeometry.ThreeChamber

@[expose] public section

open scoped Classical

variable {V : Type*} [DecidableEq V]


namespace CombinatorialGeometry

/-- Triangle inequality for gallery distance: $d(C, E) \le d(C, D) + d(D, E)$. -/
def ThreeChamberConfig.TriangleInequality {b : Building V}
    (cfg : ThreeChamberConfig b) : Prop :=
  galleryDist b.toSimplicialComplex cfg.C cfg.E ≤
    galleryDist b.toSimplicialComplex cfg.C cfg.D +
    galleryDist b.toSimplicialComplex cfg.D cfg.E

/-- Three chambers $C, D, E$ are *collinear* if $d(C, E) = d(C, D) + d(D, E)$ (i.e. $D$ lies on a
minimal gallery from $C$ to $E$). -/
def ThreeChamberConfig.IsCollinear {b : Building V}
    (cfg : ThreeChamberConfig b) : Prop :=
  galleryDist b.toSimplicialComplex cfg.C cfg.E =
    galleryDist b.toSimplicialComplex cfg.C cfg.D +
    galleryDist b.toSimplicialComplex cfg.D cfg.E

/-- A *strong isometry* between subsets of chambers $S_1, S_2$ is a map preserving the Weyl-valued
distance $\delta_W$. -/
def StrongIsometry {b : Building V} (δW : Building.WValuedDist b)
    (S₁ S₂ : Set (Finset V))
    (φ : Finset V → Finset V) : Prop :=
  IsStrongIsometry δW S₁ S₂ φ

/-- $S$ *lies in an apartment* if there is some apartment $A$ of the building whose face set contains $S$. -/
def SubsetInApartment (b : Building V)
    (S : Set (Finset V)) : Prop :=
  ∃ A ∈ b.apartmentSystem.apartments, ∀ C ∈ S, C ∈ A.faces

end CombinatorialGeometry
