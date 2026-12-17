module
public import Structure.v1.Atlas.Buildings.code.Building.Basic.Part2
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option linter.overlappingInstances false


/--
[canonical_retraction_onto_apartment](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/Basic.lean)
-/
@[path]
private lemma main
  [DecidableEq V]
  {K : ChamberComplex V}
  {𝒜 : ApartmentSystem K}
  {B : SimplicialComplex V}
  {C₀ : Finset V}
-- given
  (h_B : B ∈ 𝒜.apartments)
  (h_C : C₀ ∈ B.faces)
  (h_C_max : B.IsMaximal C₀) :
-- imply
  ∃ ρ : Finset V → Finset V, (∀ D, K.toSimplicialComplex.IsMaximal D → ρ D ∈ B.faces) ∧ (∀ D, B.IsMaximal D → ρ D = D) := by
-- proof
  classical
  have hC₀_K_max : K.toSimplicialComplex.IsMaximal C₀ :=
    𝒜.maximal_in_apt_is_maximal B h_B C₀ h_C_max
  have retract_img : ∀ D, K.toSimplicialComplex.IsMaximal D →
    ∃ E, E ∈ B.faces := by
    intro D hD_max
    obtain ⟨A', hA'mem, hC₀_in_A', hD_in_A'⟩ := 𝒜.contains_pair C₀ D hC₀_K_max hD_max
    have hC₀_max_A' := 𝒜.building_maximal_in_apt_is_apt_maximal A' hA'mem C₀
      hC₀_in_A' hC₀_K_max
    obtain ⟨φ, _, _⟩ := 𝒜.iso_exists A' hA'mem B h_B C₀ hC₀_in_A' h_C
      C₀ hC₀_max_A' h_C
    exact ⟨D.image φ.toFun, φ.map_face D hD_in_A'⟩
  refine ⟨fun D =>
    if B.IsMaximal D then
      D
    else if h : K.toSimplicialComplex.IsMaximal D then
      (retract_img D h).choose
    else D, fun D hD_max => ?_, fun D hD_Bmax => ?_⟩
  ·
    dsimp only
    split_ifs with hBmax
    · exact hBmax.1
    · exact (retract_img D hD_max).choose_spec
  ·
    dsimp only
    split_ifs
    rfl

@[path]
private lemma list_boundary_crossing_path
  {P : α → Prop} [DecidablePred P]
  {R : α → α → Prop}
  {l : List α}
-- given
  (h_l : l ≠ [])
  (h_chain : l.IsChain R)
  (h_head : P (l.head h_l))
  (h_last : ¬P (l.getLast h_l)) :
-- imply
  ∃ a b, a ∈ l ∧ b ∈ l ∧ P a ∧ ¬P b ∧ R a b := by
-- proof
  induction l with
  | nil => exact absurd rfl h_l
  | cons x xs ih =>
    if h_xs : xs = [] then
      subst h_xs
      simp at h_head h_last
      exact absurd h_head h_last
    else if h_next : P (xs.head h_xs) then
      have h_chain_rest := h_chain.tail
      have h_last_xs : ¬P (xs.getLast h_xs) := by rwa [List.getLast_cons h_xs] at h_last
      obtain ⟨a, b, ha, hb, hPa, hnPb, hRab⟩ :=
        ih h_xs h_chain_rest h_next h_last_xs
      exact ⟨a, b, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, hPa, hnPb, hRab⟩
    else
      have h_eq : xs = xs.head h_xs :: xs.tail := (List.cons_head_tail h_xs).symm
      rw [h_eq] at h_chain
      exact ⟨x, xs.head h_xs, List.mem_cons_self, List.mem_cons_of_mem _ (List.head_mem h_xs),
        by simpa using h_head, h_next, List.IsChain.rel h_chain⟩

@[path]
private lemma apt_gallery_boundary_path
  [DecidableEq V]
  {K : ChamberComplex V}
  {𝒜 : ApartmentSystem K}
  {A : SimplicialComplex V}
  {Y₀ : Set (Finset V)}
-- given
  (h_A : A ∈ 𝒜.apartments)
  (h_Y_sub : ∀ C ∈ Y₀, A.IsMaximal C)
  (h_Y_nonempty : Y₀.Nonempty)
  (h_Y_proper : ∃ D, A.IsMaximal D ∧ D ∉ Y₀) :
-- imply
  ∃ C', A.IsMaximal C' ∧ C' ∉ Y₀ ∧ ∃ D ∈ Y₀, A.Adjacent C' D := by
-- proof
  classical
  obtain ⟨B_idx, M, cc, hcc_eq, _, _, _, _, _⟩ :=
    𝒜.apt_is_coxeter A h_A
  subst hcc_eq
  obtain ⟨C_in, hC_in⟩ := h_Y_nonempty
  obtain ⟨D_out, hD_out_max, hD_out_not⟩ := h_Y_proper
  have hC_in_max := h_Y_sub C_in hC_in
  have hD_out_max' := hD_out_max
  obtain ⟨g, hg_head, hg_last⟩ := cc.gallery_connected C_in D_out hC_in_max hD_out_max'
  have hg_ne : g.chambers ≠ [] := List.ne_nil_of_length_pos g.length_pos
  have hg_head_val : g.chambers.head hg_ne = C_in := by
    have h := List.head?_eq_some_head hg_ne; rw [h] at hg_head
    exact Option.some_injective _ hg_head
  have hg_last_val : g.chambers.getLast hg_ne = D_out := by
    have h := List.getLast?_eq_some_getLast hg_ne; rw [h] at hg_last
    exact Option.some_injective _ hg_last
  have hchain := g.adjacent_consecutive
  have hhead_P : (g.chambers.head hg_ne) ∈ Y₀ := hg_head_val ▸ hC_in
  have hlast_nP : (g.chambers.getLast hg_ne) ∉ Y₀ := hg_last_val ▸ hD_out_not
  obtain ⟨a, b, _, _, ha_in, hb_not, hab_adj⟩ :=
    list_boundary_crossing_path (P := (· ∈ Y₀)) hg_ne hchain hhead_P hlast_nP
  exact ⟨b, hab_adj.2.1, hb_not, a, ha_in, Finset.Adjacent hab_adj⟩

@[path]
private lemma nonmaximal_galleryDist_zero_path
  [DecidableEq V]
  {K : SimplicialComplex V}
  {C D : Finset V}
-- given
  (h_nomax : ¬ K.IsMaximal C) :
-- imply
  galleryDist K C D = 0 := by
-- proof
  if h_CD : C = D then
    subst h_CD
    exact galleryDist_self K C
  else
    unfold galleryDist
    simp only [h_CD, ↓reduceIte]
    have hempty : {n | ∃ g : Gallery K, g.Connects C D ∧ g.length = n} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨g, hconn, -⟩
      apply h_nomax
      have hne_nil : g.chambers ≠ [] := by
        intro h
        have := g.length_pos
        simp [h] at this
      have hhead := hconn.1
      rw [List.head?_eq_some_head hne_nil] at hhead
      have heq := Option.some_injective _ hhead
      rw [← heq]
      exact g.all_maximal _ (List.head_mem hne_nil)
    rw [hempty, Nat.sInf_empty]

@[path]
private lemma galleryDist_pos_of_maximal_ne_path
  [DecidableEq V]
  {K : ChamberComplex V}
  {C D : Finset V}
-- given
  (h_Cmax : K.toSimplicialComplex.IsMaximal C)
  (h_Dmax : K.toSimplicialComplex.IsMaximal D)
  (h_ne : C ≠ D) :
-- imply
  0 < galleryDist K.toSimplicialComplex C D := by
-- proof
  unfold galleryDist
  simp only [h_ne, ↓reduceIte]
  obtain ⟨g, hg_head, hg_last⟩ := K.gallery_connected C D h_Cmax h_Dmax
  have hnonempty : {n | ∃ g : Gallery K.toSimplicialComplex,
    g.Connects C D ∧ g.length = n}.Nonempty :=
    ⟨g.length, g, ⟨hg_head, hg_last⟩, rfl⟩
  by_contra h
  push Not at h
  have h0 : sInf {n | ∃ g : Gallery K.toSimplicialComplex,
    g.Connects C D ∧ g.length = n} = 0 := Nat.le_zero.mp h
  rw [Nat.sInf_eq_zero] at h0
  obtain ⟨g0, ⟨hconn0_head, hconn0_last⟩, hlen0⟩ | hempty := h0
  ·
    have hcl : g0.chambers.length = 1 := by
      have := g0.length_pos; unfold Gallery.length at hlen0; omega
    have hone : ∃ x, g0.chambers = [x] := by
      match g0.chambers, hcl with
      | [x], _ => exact ⟨x, rfl⟩
    obtain ⟨x, hx⟩ := hone
    simp [hx] at hconn0_head hconn0_last
    exact h_ne (hconn0_head.symm.trans hconn0_last)
  · exact absurd hempty (Set.nonempty_iff_ne_empty.mp hnonempty)


public abbrev canonical_retraction_onto_apartment
  [DecidableEq V]
  [DecidableEq V]
  {K : ChamberComplex V}
  {𝒜 : ApartmentSystem K}
  {B : SimplicialComplex V}
  {C₀ : Finset V}
-- given
  (hB : B ∈ 𝒜.apartments)
  (hC₀_B : C₀ ∈ B.faces)
  (hC₀_max_B : B.IsMaximal C₀) :
-- imply
  ∃ ρ : Finset V → Finset V, (∀ D, K.toSimplicialComplex.IsMaximal D → ρ D ∈ B.faces) ∧ (∀ D, B.IsMaximal D → ρ D = D) :=
-- proof
  main (K := K) (𝒜 := 𝒜) (B := B) (C₀ := C₀) hB hC₀_B hC₀_max_B

public abbrev list_boundary_crossing
  {R : α → α → Prop}
  {l : List α}
-- given
  (P : α → Prop)
  [DecidablePred P]
  (hl : l ≠ [])
  (hchain : l.IsChain R)
  (hhead : P (l.head hl))
  (hlast : ¬P (l.getLast hl)) :
-- imply
  ∃ a b, a ∈ l ∧ b ∈ l ∧ P a ∧ ¬P b ∧ R a b :=
-- proof
  list_boundary_crossing_path (R := R) (l := l) (P := P) hl hchain hhead hlast

public abbrev ApartmentSystem.apt_gallery_boundary
  [DecidableEq V]
  [DecidableEq V]
  {K : ChamberComplex V}
  {𝒜 : ApartmentSystem K}
  {A : SimplicialComplex V}
  {Y₀ : Set (Finset V)}
-- given
  (hA : A ∈ 𝒜.apartments)
  (hY₀_sub : ∀ C ∈ Y₀, A.IsMaximal C)
  (hY₀_nonempty : Y₀.Nonempty)
  (hY₀_proper : ∃ D, A.IsMaximal D ∧ D ∉ Y₀) :
-- imply
  ∃ C', A.IsMaximal C' ∧ C' ∉ Y₀ ∧ ∃ D ∈ Y₀, A.Adjacent C' D :=
-- proof
  apt_gallery_boundary_path (K := K) (𝒜 := 𝒜) (A := A) (Y₀ := Y₀)
    hA hY₀_sub hY₀_nonempty hY₀_proper

public abbrev nonmaximal_galleryDist_zero
  [DecidableEq V]
  {K : SimplicialComplex V}
  {C : Finset V}
  {D : Finset V}
-- given
  (hnomax : ¬ K.IsMaximal C) :
-- imply
  galleryDist K C D = 0 :=
-- proof
  nonmaximal_galleryDist_zero_path (K := K) (C := C) (D := D) hnomax

public abbrev galleryDist_pos_of_maximal_ne
  [DecidableEq V]
  {K : ChamberComplex V}
  {C D : Finset V}
-- given
  (hCmax : K.toSimplicialComplex.IsMaximal C)
  (hDmax : K.toSimplicialComplex.IsMaximal D)
  (hne : C ≠ D) :
-- imply
  0 < galleryDist K.toSimplicialComplex C D :=
-- proof
  galleryDist_pos_of_maximal_ne_path (K := K) (C := C) (D := D) hCmax hDmax hne


-- created on 2026-10-24
-- updated on 2026-12-17
