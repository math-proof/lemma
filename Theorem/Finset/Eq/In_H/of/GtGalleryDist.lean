module

public import Mathlib
public import Structure.v1.Atlas.Buildings.code.Building.CombinatorialGeometry.RetractionHalfApartments

public section

open CombinatorialGeometry
open scoped Classical


namespace CombinatorialGeometry

section
variable {V : Type*} [DecidableEq V]

/-- Every building canonically satisfies `ThreeChamberHypotheses`. -/
private theorem threeChamberHypotheses_of_building (b : Building V) :
    ThreeChamberHypotheses b where
  gallery_concat := by
    intro C₁ C₂ C₃ g₁ g₂ hconn₁ hconn₂
    have hne₁ : g₁.chambers ≠ [] := List.ne_nil_of_length_pos g₁.length_pos
    have hne₂ : g₂.chambers ≠ [] := List.ne_nil_of_length_pos g₂.length_pos

    have hhead₂ : g₂.chambers.head? = some C₂ := hconn₂.1
    have hlast₁ : g₁.chambers.getLast? = some C₂ := hconn₁.2
    have hlast₂ : g₂.chambers.getLast? = some C₃ := hconn₂.2

    have ⟨rest₂, hg₂_eq⟩ : ∃ rest₂, g₂.chambers = C₂ :: rest₂ := by
      obtain ⟨a, t, heq⟩ := List.exists_cons_of_ne_nil hne₂
      rw [heq, List.head?] at hhead₂
      simp at hhead₂
      exact ⟨t, by rw [heq, hhead₂]⟩

    set cs := g₁.chambers ++ rest₂ with cs_def
    have hcs_pos : cs.length > 0 := by
      rw [cs_def, List.length_append]
      have := g₁.length_pos
      omega
    have hcs_max : ∀ C ∈ cs, b.toSimplicialComplex.IsMaximal C := by
      intro C hC
      rw [cs_def, List.mem_append] at hC
      rcases hC with h | h
      · exact g₁.all_maximal C h
      · exact g₂.all_maximal C (hg₂_eq ▸ List.mem_cons_of_mem _ h)

    have hcs_chain : List.IsChain b.toSimplicialComplex.Adjacent cs := by
      rw [cs_def, List.isChain_append]
      refine ⟨g₁.adjacent_consecutive, (hg₂_eq ▸ g₂.adjacent_consecutive).tail, ?_⟩
      intro x hx y hy
      rw [Option.mem_def] at hx hy

      have hx_eq : x = C₂ := by
        have : g₁.chambers.getLast? = some x := hx
        rw [hlast₁] at this
        exact (Option.some_injective _ this).symm
      subst hx_eq

      cases rest₂ with
      | nil => simp [List.head?] at hy
      | cons a t =>
        simp [List.head?] at hy
        subst hy
        exact (hg₂_eq ▸ g₂.adjacent_consecutive).rel_head

    refine ⟨⟨cs, hcs_pos, hcs_max, hcs_chain⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    ·
      show cs.head? = some C₁
      rw [cs_def, List.head?_append_of_ne_nil _ hne₁]
      exact hconn₁.1
    ·
      show cs.getLast? = some C₃
      rw [cs_def, List.getLast?_append]
      cases rest₂ with
      | nil =>
        simp [Option.or, List.getLast?]

        rw [hg₂_eq] at hlast₂
        simp [List.getLast?] at hlast₂
        rw [← hlast₂]
        exact hlast₁
      | cons a t =>
        have hne_rest : (a :: t) ≠ [] := List.cons_ne_nil _ _
        have hsome := List.getLast?_eq_some_getLast hne_rest
        rw [hsome, Option.some_or]
        rw [hg₂_eq] at hlast₂
        rw [List.getLast?_cons_cons] at hlast₂
        rw [← hsome]
        exact hlast₂
    ·
      show cs.length - 1 = g₁.length + g₂.length
      rw [cs_def, List.length_append]
      simp only [Gallery.length]
      have hg₂_len : g₂.chambers.length = rest₂.length + 1 := by
        rw [hg₂_eq, List.length_cons]
      have := g₁.length_pos
      omega
    ·
      show C₂ ∈ cs
      rw [cs_def, List.mem_append]
      left
      exact List.mem_of_getLast? hlast₁
  minimal_gallery_exists := by
    intro C D hC hD
    by_cases h : C = D
    ·
      subst h
      exact ⟨⟨[C], by simp, fun E hE => by simp at hE; subst hE; exact hC,
              List.IsChain.singleton C⟩,
             ⟨by simp, by simp⟩,
             by simp [Gallery.length, galleryDist_self]⟩
    ·
      obtain ⟨g₀, hconn₀⟩ := b.toChamberComplex.gallery_connected C D hC hD
      have hne : {n | ∃ g : Gallery b.toSimplicialComplex, g.Connects C D ∧ g.length = n}.Nonempty :=
        ⟨g₀.length, g₀, ⟨hconn₀.1, hconn₀.2⟩, rfl⟩
      obtain ⟨g, hconn, hlen⟩ := Nat.sInf_mem hne
      exact ⟨g, hconn, by unfold galleryDist; rw [if_neg h]; exact hlen⟩

/-- Three-chambers-in-a-common-apartment: if $C_1, C_2, C_3$ are collinear chambers (i.e.
$d(C_1, C_3) = d(C_1, C_2) + d(C_2, C_3)$), then they all lie in some common apartment. -/
private theorem three_chambers_common_apartment (b : Building V)
    (hyp : ThreeChamberHypotheses b)
    (C₁ C₂ C₃ : Finset V)
    (hC₁ : b.toSimplicialComplex.IsMaximal C₁)
    (hC₂ : b.toSimplicialComplex.IsMaximal C₂)
    (hC₃ : b.toSimplicialComplex.IsMaximal C₃)
    (hcollinear : galleryDist b.toSimplicialComplex C₁ C₃ =
      galleryDist b.toSimplicialComplex C₁ C₂ +
      galleryDist b.toSimplicialComplex C₂ C₃) :
    ∃ A ∈ b.apartmentSystem.apartments,
      C₁ ∈ A.faces ∧ C₂ ∈ A.faces ∧ C₃ ∈ A.faces := by

  obtain ⟨g₁, hconn₁, hmin₁⟩ := hyp.minimal_gallery_exists C₁ C₂ hC₁ hC₂
  obtain ⟨g₂, hconn₂, hmin₂⟩ := hyp.minimal_gallery_exists C₂ C₃ hC₂ hC₃

  obtain ⟨g₃, hconn₃, hlen₃, hC₂_mem⟩ :=
    hyp.gallery_concat C₁ C₂ C₃ g₁ g₂ hconn₁ hconn₂

  have hmin₃ : g₃.length = galleryDist b.toSimplicialComplex C₁ C₃ := by
    rw [hlen₃, hmin₁, hmin₂, ← hcollinear]

  obtain ⟨A, hA, hC₁A, hC₃A⟩ := b.apartmentSystem.contains_pair C₁ C₃ hC₁ hC₃

  have hall_in_A : ∀ E ∈ g₃.chambers, E ∈ A.faces :=
    b.apartmentSystem.gallery_convex A hA C₁ C₃ hC₁A hC₁ hC₃A hC₃ g₃ hconn₃ hmin₃

  exact ⟨A, hA, hC₁A, hall_in_A C₂ hC₂_mem, hC₃A⟩

end

/--
[retraction_case_further](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/CombinatorialGeometry/RetractionHalfApartments.lean)
-/
public theorem retraction_case_further
  [DecidableEq V]
  {b : Building V}
  {cfg : RetractionHalfApartmentConfig b}
-- given
  (hfurther : galleryDist b.toSimplicialComplex cfg.C' cfg.D > galleryDist b.toSimplicialComplex cfg.C cfg.D) :
-- imply
  cfg.ρ cfg.D = cfg.ρ' cfg.D ∧ cfg.ρ cfg.D ∈ cfg.H := by
-- proof
  have hcollinear : galleryDist b.toSimplicialComplex cfg.C' cfg.D =
    galleryDist b.toSimplicialComplex cfg.C' cfg.C +
    galleryDist b.toSimplicialComplex cfg.C cfg.D := by
    have hbound := cfg.adj_triangle
    rw [cfg.adj_dist']
    omega
  have hyp := threeChamberHypotheses_of_building b
  have hcommon := three_chambers_common_apartment b hyp cfg.C' cfg.C cfg.D cfg.hC' cfg.hC cfg.hD
    hcollinear
  have hcommon' : ∃ B ∈ b.apartmentSystem.apartments,
    cfg.C ∈ B.faces ∧ cfg.C' ∈ B.faces ∧ cfg.D ∈ B.faces := by
    obtain ⟨B, hB, hC'B, hCB, hDB⟩ := hcommon
    exact ⟨B, hB, hCB, hC'B, hDB⟩
  constructor
  ·
    exact cfg.retraction_agree_on_common_apt hcommon'
  ·
    have hρD_face := cfg.ρ_maps_to_A cfg.D cfg.hD
    have hρD_max := cfg.ρ_maximal cfg.D cfg.hD
    have hdist_C : galleryDist b.toSimplicialComplex cfg.C (cfg.ρ cfg.D) =
      galleryDist b.toSimplicialComplex cfg.C cfg.D :=
      cfg.ρ_preserves_dist_C cfg.D cfg.hD
    rw [cfg.H_char (cfg.ρ cfg.D) hρD_face hρD_max, hdist_C]
    have hρ_eq := cfg.retraction_agree_on_common_apt hcommon'
    rwa [hρ_eq, cfg.ρ'_preserves_dist_C' cfg.D cfg.hD]

end CombinatorialGeometry

namespace CombinatorialGeometry

/--
[retraction_case_closer](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/CombinatorialGeometry/RetractionHalfApartments.lean)
-/
public theorem retraction_case_closer
  [DecidableEq V]
  {b : Building V}
  {cfg : RetractionHalfApartmentConfig b}
-- given
  (hcloser : galleryDist b.toSimplicialComplex cfg.C' cfg.D < galleryDist b.toSimplicialComplex cfg.C cfg.D) :
-- imply
  cfg.ρ cfg.D = cfg.ρ' cfg.D ∧ cfg.ρ cfg.D ∈ cfg.H' := by
-- proof
  have hcollinear : galleryDist b.toSimplicialComplex cfg.C cfg.D =
    galleryDist b.toSimplicialComplex cfg.C cfg.C' +
    galleryDist b.toSimplicialComplex cfg.C' cfg.D := by
    have hbound := cfg.adj_triangle'
    rw [cfg.adj_dist]
    omega
  have hyp := threeChamberHypotheses_of_building b
  have hcommon := three_chambers_common_apartment b hyp cfg.C cfg.C' cfg.D cfg.hC cfg.hC' cfg.hD
    hcollinear
  have hcommon' : ∃ B ∈ b.apartmentSystem.apartments,
    cfg.C ∈ B.faces ∧ cfg.C' ∈ B.faces ∧ cfg.D ∈ B.faces := by
    obtain ⟨B, hB, hCB, hC'B, hDB⟩ := hcommon
    exact ⟨B, hB, hCB, hC'B, hDB⟩
  constructor
  · exact cfg.retraction_agree_on_common_apt hcommon'
  · have hρD_face := cfg.ρ_maps_to_A cfg.D cfg.hD
    have hρD_max := cfg.ρ_maximal cfg.D cfg.hD
    rw [cfg.H'_char (cfg.ρ cfg.D) hρD_face hρD_max]
    have hρ_eq := cfg.retraction_agree_on_common_apt hcommon'
    rw [hρ_eq, cfg.ρ'_preserves_dist_C' cfg.D cfg.hD,
      ← hρ_eq, cfg.ρ_preserves_dist_C cfg.D cfg.hD]
    exact hcloser

end CombinatorialGeometry

namespace CombinatorialGeometry

/--
[retraction_case_equal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/CombinatorialGeometry/RetractionHalfApartments.lean)
-/
public theorem retraction_case_equal
  [DecidableEq V]
  {b : Building V}
  {cfg : RetractionHalfApartmentConfig b}
-- given
  (hequal : galleryDist b.toSimplicialComplex cfg.C' cfg.D = galleryDist b.toSimplicialComplex cfg.C cfg.D) :
-- imply
  cfg.ρ cfg.D ∈ cfg.H' ∧ cfg.ρ' cfg.D ∈ cfg.H ∧ cfg.s_reflection (cfg.ρ cfg.D) = cfg.ρ' cfg.D := by
-- proof
  have hρD_in_H' : cfg.ρ cfg.D ∈ cfg.H' := by
    have hρD_face := cfg.ρ_maps_to_A cfg.D cfg.hD
    have hρD_max := cfg.ρ_maximal cfg.D cfg.hD
    rw [cfg.H'_char (cfg.ρ cfg.D) hρD_face hρD_max]
    have hdist_C : galleryDist b.toSimplicialComplex cfg.C (cfg.ρ cfg.D) =
      galleryDist b.toSimplicialComplex cfg.C cfg.D :=
      cfg.ρ_preserves_dist_C cfg.D cfg.hD
    have hdist_C'_le : galleryDist b.toSimplicialComplex cfg.C' (cfg.ρ cfg.D) ≤
      galleryDist b.toSimplicialComplex cfg.C' cfg.D :=
      cfg.ρ_diminishes_dist_C' cfg.D cfg.hD
    have h_le : galleryDist b.toSimplicialComplex cfg.C' (cfg.ρ cfg.D) ≤
      galleryDist b.toSimplicialComplex cfg.C (cfg.ρ cfg.D) := by
      rw [hdist_C, ← hequal]; exact hdist_C'_le
    have hne := cfg.coxeter_dist_ne (cfg.ρ cfg.D) hρD_face hρD_max
    exact lt_of_le_of_ne h_le hne
  have hρ'D_in_H : cfg.ρ' cfg.D ∈ cfg.H := by
    have hρ'D_face := cfg.ρ'_maps_to_A cfg.D cfg.hD
    have hρ'D_max := cfg.ρ'_maximal cfg.D cfg.hD
    rw [cfg.H_char (cfg.ρ' cfg.D) hρ'D_face hρ'D_max]
    have hdist_C' : galleryDist b.toSimplicialComplex cfg.C' (cfg.ρ' cfg.D) =
      galleryDist b.toSimplicialComplex cfg.C' cfg.D :=
      cfg.ρ'_preserves_dist_C' cfg.D cfg.hD
    have hdist_C_le : galleryDist b.toSimplicialComplex cfg.C (cfg.ρ' cfg.D) ≤
      galleryDist b.toSimplicialComplex cfg.C cfg.D :=
      cfg.ρ'_diminishes_dist_C cfg.D cfg.hD
    have h_le : galleryDist b.toSimplicialComplex cfg.C (cfg.ρ' cfg.D) ≤
      galleryDist b.toSimplicialComplex cfg.C' (cfg.ρ' cfg.D) := by
      rw [hdist_C', hequal]; exact hdist_C_le
    have hne : galleryDist b.toSimplicialComplex cfg.C (cfg.ρ' cfg.D) ≠
      galleryDist b.toSimplicialComplex cfg.C' (cfg.ρ' cfg.D) := by
      intro heq
      exact cfg.coxeter_dist_ne (cfg.ρ' cfg.D) hρ'D_face hρ'D_max heq.symm
    exact lt_of_le_of_ne h_le hne
  exact ⟨hρD_in_H', hρ'D_in_H, cfg.s_reflection_eq_of_equal_dist hequal⟩

end CombinatorialGeometry


-- created on 2026-10-23
