module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.Buildings.code.Building.Infinity.SectorGallery
open ChamberComplex AffineBuilding
public section


/--
[simplicial_map_apt_preserves_maximal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/Infinity/SectorGallery.lean)
-/
@[path]
private lemma main
  {V : Type}
  [DecidableEq V]
  {b : Building V}
  {A' : SimplicialComplex V}
  {A : SimplicialComplex V}
  {ρ : SimplicialMap A' A}
  {C : Finset V}
-- given
  (h_A' : A' ∈ b.apartmentSystem.apartments)
  (h_A : A ∈ b.apartmentSystem.apartments)
  (h_C : C ∈ A'.faces)
  (h_C_max : A'.IsMaximal C) :
-- imply
  A.IsMaximal (Finset.image ρ.toFun C) := by
-- proof
  have : A' ∈ b.apartmentSystem.apartments := h_A'
  have : A'.IsMaximal C := h_C_max
  let 𝒜 := b.apartmentSystem
  let bldgSC := b.toChamberComplex.toSimplicialComplex
  let φ (s : Finset V) : Finset V := s.image ρ.toFun
  let S₁ : Set (Finset V) := {C}
  have hφ_into_A : ∀ C₁ ∈ S₁, φ C₁ ∈ A.faces := by
    intro C₁ hC₁
    have h := Set.eq_of_mem_singleton hC₁
    rw [h]
    exact ρ.map_face C h_C
  have hφ_dist : ∀ C₁ ∈ S₁, ∀ D ∈ S₁,
    galleryDist bldgSC (φ C₁) (φ D) = galleryDist bldgSC C₁ D := by
    intro C₁ hC₁ D hD
    rw [Set.eq_of_mem_singleton hC₁, Set.eq_of_mem_singleton hD]
    simp [galleryDist_self]
  exact (galleryDist_preserving_maps_to_maximal 𝒜 A h_A S₁ φ hφ_into_A hφ_dist C
    (Set.mem_singleton C)).1


-- created on 2026-10-24
