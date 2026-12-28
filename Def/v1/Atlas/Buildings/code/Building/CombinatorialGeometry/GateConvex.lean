/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/CombinatorialGeometry/GateConvex.lean -/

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

@[expose] public section

open scoped Classical

variable {V : Type*} [DecidableEq V]


namespace CombinatorialGeometry

/-- $\sigma$ is *gate-convex* in apartment $A$ if its chambers are maximal in $A$ and every
maximal chamber $D$ of $A$ has a gate inside $\sigma$. -/
def IsGateConvexInApartment (K : SimplicialComplex V)
    (A : SimplicialComplex V) (σ : Set (Finset V)) : Prop :=
  (∀ C ∈ σ, C ∈ A.faces ∧ A.IsMaximal C) ∧
  ∀ D, A.IsMaximal D → ∃ G ∈ σ, IsGate K σ D G

/-- A *half-apartment* of $K$ is the set of fixed chambers of some folding $f$. -/
def IsHalfApartment (K : ChamberComplex V) (_A : SimplicialComplex V)
    (H : Set (Finset V)) : Prop :=
  ∃ f : Folding K, H = f.fixedChambers

end CombinatorialGeometry
