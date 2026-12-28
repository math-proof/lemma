module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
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
public import Lemma.Group.Atlas.v1.Buildings.code.Building.CombinatorialGeometry.ThreeChamber
open scoped Classical


public section

namespace CombinatorialGeometry

/--
[auxiliary_retraction_exists](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/CombinatorialGeometry/StrongIsoAuxiliary.lean)
-/
@[path]
theorem auxiliary_retraction_exists
  [DecidableEq V]
  {b : Building V}
  {δW : Building.WValuedDist b}
  {A : SimplicialComplex V}
  {C : Finset V}
-- given
  (hA : A ∈ b.apartmentSystem.apartments)
  (hC : A.IsMaximal C) :
-- imply
  ∃ (ρ : Finset V → Finset V), (∀ D, b.toChamberComplex.toSimplicialComplex.IsMaximal D → ρ D ∈ A.faces ∧ A.IsMaximal (ρ D)) ∧ (∀ D, D ∈ A.faces → A.IsMaximal D → ρ D = D) ∧ (∀ D, b.toChamberComplex.toSimplicialComplex.IsMaximal D → δW.delta C (ρ D) = δW.delta C D) ∧ (∀ D, b.toChamberComplex.toSimplicialComplex.IsMaximal D → δW.delta (ρ D) C = δW.delta D C) ∧ (∀ D₁ D₂, b.toChamberComplex.toSimplicialComplex.Adjacent D₁ D₂ → ρ D₁ = ρ D₂ ∨ A.Adjacent (ρ D₁) (ρ D₂)) :=
-- proof
  δW.delta_retraction_preserves A hA C hC

end CombinatorialGeometry

namespace CombinatorialGeometry

/--
[strong_isometry_determined_by_retraction](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/CombinatorialGeometry/StrongIsoAuxiliary.lean)
-/
@[path]
theorem strong_isometry_determined_by_retraction
  [DecidableEq V]
  {b : Building V}
  {δW : Building.WValuedDist b}
  {A : SimplicialComplex V}
  {C : Finset V}
  {ρ : Finset V → Finset V}
  {Y : Set (Finset V)}
  {f : Finset V → Finset V}
-- given
  (hA : A ∈ b.apartmentSystem.apartments)
  (hC : A.IsMaximal C)
  (hρ_max : ∀ D, b.toChamberComplex.toSimplicialComplex.IsMaximal D → ρ D ∈ A.faces ∧ A.IsMaximal (ρ D))
  (hρ_fix : ∀ D, D ∈ A.faces → A.IsMaximal D → ρ D = D)
  (hρ_delta : ∀ D, b.toChamberComplex.toSimplicialComplex.IsMaximal D → δW.delta C (ρ D) = δW.delta C D)
  (hY : ∀ y ∈ Y, b.toChamberComplex.toSimplicialComplex.IsMaximal y)
  (hf_img : ∀ y ∈ Y, f y ∈ A.faces)
  (hf_delta : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, δW.delta (f y₁) (f y₂) = δW.delta y₁ y₂) :
-- imply
  ∀ y ∈ Y, ρ y = f y :=
-- proof
  δW.delta_retraction_agrees_with_iso A hA C hC ρ hρ_max hρ_fix hρ_delta Y f hY hf_img hf_delta

end CombinatorialGeometry


-- created on 2026-10-23
