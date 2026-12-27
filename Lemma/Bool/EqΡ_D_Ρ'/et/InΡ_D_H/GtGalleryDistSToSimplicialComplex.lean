import Mathlib
import Initialize.Tactic.Attr.Basic
import Structure.v1.Atlas.Buildings.code.Building.CombinatorialGeometry.RetractionHalfApartments
open CombinatorialGeometry
open scoped Classical


/--
[retraction_case_further](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/CombinatorialGeometry/RetractionHalfApartments.lean)
-/
@[path]
private lemma main
  [DecidableEq V]
  {b : Building V}
  {c : RetractionHalfApartmentConfig b}
-- given
  (h : galleryDist b.toSimplicialComplex c.C' c.D > galleryDist b.toSimplicialComplex c.C c.D) :
-- imply
  c.ρ c.D = c.ρ' c.D ∧ c.ρ c.D ∈ c.H := by
-- proof
  have hcollinear : galleryDist b.toSimplicialComplex c.C' c.D =
    galleryDist b.toSimplicialComplex c.C' c.C +
    galleryDist b.toSimplicialComplex c.C c.D := by
    have hbound := c.adj_triangle
    rw [c.adj_dist']
    clear h
    omega
  have hyp := threeChamberHypotheses_of_building b
  have hcommon := three_chambers_common_apartment b hyp c.C' c.C c.D c.hC' c.hC c.hD
    hcollinear
  have hcommon' : ∃ B ∈ b.apartmentSystem.apartments,
    c.C ∈ B.faces ∧ c.C' ∈ B.faces ∧ c.D ∈ B.faces := by
    obtain ⟨B, hB, hC'B, hCB, hDB⟩ := hcommon
    exact ⟨B, hB, hCB, hC'B, hDB⟩
  constructor
  ·
    exact c.retraction_agree_on_common_apt hcommon'
  ·
    have hρD_face := c.ρ_maps_to_A c.D c.hD
    have hρD_max := c.ρ_maximal c.D c.hD
    have hdist_C : galleryDist b.toSimplicialComplex c.C (c.ρ c.D) =
      galleryDist b.toSimplicialComplex c.C c.D :=
      c.ρ_preserves_dist_C c.D c.hD
    rw [c.H_char (c.ρ c.D) hρD_face hρD_max, hdist_C]
    have hρ_eq := c.retraction_agree_on_common_apt hcommon'
    rwa [hρ_eq, c.ρ'_preserves_dist_C' c.D c.hD]

lemma retraction_case_further
  [DecidableEq V]
  {b : Building V}
  {c : RetractionHalfApartmentConfig b}
-- given
  (h : galleryDist b.toSimplicialComplex c.C' c.D > galleryDist b.toSimplicialComplex c.C c.D) :
-- imply
  c.ρ c.D = c.ρ' c.D ∧ c.ρ c.D ∈ c.H := by
-- proof
  main h

/--
[retraction_case_closer](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/CombinatorialGeometry/RetractionHalfApartments.lean)
-/
lemma retraction_case_closer
  [DecidableEq V]
  {b : Building V}
  {c : RetractionHalfApartmentConfig b}
-- given
  (h : galleryDist b.toSimplicialComplex c.C' c.D < galleryDist b.toSimplicialComplex c.C c.D) :
-- imply
  c.ρ c.D = c.ρ' c.D ∧ c.ρ c.D ∈ c.H' := by
-- proof
  have hcollinear : galleryDist b.toSimplicialComplex c.C c.D =
    galleryDist b.toSimplicialComplex c.C c.C' +
    galleryDist b.toSimplicialComplex c.C' c.D := by
    have hbound := c.adj_triangle'
    rw [c.adj_dist]
    omega
  have hyp := threeChamberHypotheses_of_building b
  have hcommon := three_chambers_common_apartment b hyp c.C c.C' c.D c.hC c.hC' c.hD
    hcollinear
  have hcommon' : ∃ B ∈ b.apartmentSystem.apartments,
    c.C ∈ B.faces ∧ c.C' ∈ B.faces ∧ c.D ∈ B.faces := by
    obtain ⟨B, hB, hCB, hC'B, hDB⟩ := hcommon
    exact ⟨B, hB, hCB, hC'B, hDB⟩
  constructor
  ·
    exact c.retraction_agree_on_common_apt hcommon'
  ·
    have hρD_face := c.ρ_maps_to_A c.D c.hD
    have hρD_max := c.ρ_maximal c.D c.hD
    rw [c.H'_char (c.ρ c.D) hρD_face hρD_max]
    have hρ_eq := c.retraction_agree_on_common_apt hcommon'
    rw [hρ_eq, c.ρ'_preserves_dist_C' c.D c.hD, ← hρ_eq, c.ρ_preserves_dist_C c.D c.hD]
    simpa using h

/--
[retraction_case_equal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/CombinatorialGeometry/RetractionHalfApartments.lean)
-/
lemma retraction_case_equal
  [DecidableEq V]
  {b : Building V}
  {c : RetractionHalfApartmentConfig b}
-- given
  (h : galleryDist b.toSimplicialComplex c.C' c.D = galleryDist b.toSimplicialComplex c.C c.D) :
-- imply
  c.ρ c.D ∈ c.H' ∧ c.ρ' c.D ∈ c.H ∧ c.s_reflection (c.ρ c.D) = c.ρ' c.D := by
-- proof
  have hρD_in_H' : c.ρ c.D ∈ c.H' := by
    have hρD_face := c.ρ_maps_to_A c.D c.hD
    have hρD_max := c.ρ_maximal c.D c.hD
    rw [c.H'_char (c.ρ c.D) hρD_face hρD_max]
    have hdist_C : galleryDist b.toSimplicialComplex c.C (c.ρ c.D) =
      galleryDist b.toSimplicialComplex c.C c.D :=
      c.ρ_preserves_dist_C c.D c.hD
    have hdist_C'_le : galleryDist b.toSimplicialComplex c.C' (c.ρ c.D) ≤
      galleryDist b.toSimplicialComplex c.C' c.D :=
      c.ρ_diminishes_dist_C' c.D c.hD
    refine lt_of_le_of_ne ?_ (c.coxeter_dist_ne (c.ρ c.D) hρD_face hρD_max)
    rwa [hdist_C, ← h]
  refine ⟨hρD_in_H', ?_, c.s_reflection_eq_of_equal_dist h⟩
  have hρ'D_face := c.ρ'_maps_to_A c.D c.hD
  have hρ'D_max := c.ρ'_maximal c.D c.hD
  rw [c.H_char (c.ρ' c.D) hρ'D_face hρ'D_max]
  have hdist_C' : galleryDist b.toSimplicialComplex c.C' (c.ρ' c.D) =
    galleryDist b.toSimplicialComplex c.C' c.D :=
    c.ρ'_preserves_dist_C' c.D c.hD
  have hdist_C_le : galleryDist b.toSimplicialComplex c.C (c.ρ' c.D) ≤
    galleryDist b.toSimplicialComplex c.C c.D :=
    c.ρ'_diminishes_dist_C c.D c.hD
  refine lt_of_le_of_ne ?_ ?_
  ·
    rwa [hdist_C', h]
  ·
    intro heq
    exact c.coxeter_dist_ne (c.ρ' c.D) hρ'D_face hρ'D_max heq.symm


-- created on 2026-10-23
-- updated on 2026-12-27
