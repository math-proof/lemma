module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.Buildings.code.ChamberComplex.Uniqueness
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open SimplicialComplex
open scoped Classical


/--
[agreeOn_imp_agreeOnImage](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Uniqueness.lean)
-/
@[path]
private lemma main
  [DecidableEq V]
  [DecidableEq W]
  {K : SimplicialComplex V}
  {L : SimplicialComplex W}
  {f g : Morphism K L}
  {C : Finset V}
-- given
  (h : AgreeOn f g C) :
-- imply
  AgreeOnImage f g C := by
-- proof
  unfold AgreeOnImage
  apply Finset.image_congr
  intro x hx
  exact h x hx

private lemma agree_image_next_chamber_path
  [DecidableEq V]
  [DecidableEq W]
  {K : SimplicialComplex V}
  {L : SimplicialComplex W}
  {C₁ C₂ : Finset V}
  {f g : Morphism K L}
-- given
  (h_L : AtMostTwoChambers L)
  (h_f : f.IsChamberMap)
  (h_g : g.IsChamberMap)
  (h_fF : f.PreservesFacets)
  (h_gF : g.PreservesFacets)
  (h_f_ns : f.NonStutteringAdj)
  (h_g_ns : g.NonStutteringAdj)
  (h_compat : SubFaceCompatible f g)
  (h_adj : K.Adjacent C₁ C₂)
  (h_C₁_max : K.IsMaximal C₁)
  (h_agree : AgreeOnImage f g C₁) :
-- imply
  AgreeOnImage f g C₂ := by
-- proof
  have h_adj' := h_adj
  obtain ⟨_, hC₂, _, F, hFC₁, hFC₂⟩ := h_adj'
  have hFimg : AgreeOnImage f g F := h_compat C₁ h_C₁_max h_agree F hFC₁.1
  have hfFC₂ : L.IsFacet (F.image f.toFun) (C₂.image f.toFun) := h_fF F C₂ hFC₂
  have hgFC₂ : L.IsFacet (F.image f.toFun) (C₂.image g.toFun) :=
    hFimg ▸ h_gF F C₂ hFC₂
  have hfFC₁ : L.IsFacet (F.image f.toFun) (C₁.image f.toFun) := h_fF F C₁ hFC₁
  have hfC₁_max : L.IsMaximal (C₁.image f.toFun) := h_f C₁ h_C₁_max
  have hfC₂_max : L.IsMaximal (C₂.image f.toFun) := h_f C₂ hC₂
  have hgC₂_max : L.IsMaximal (C₂.image g.toFun) := h_g C₂ hC₂
  have hf_ne : C₁.image f.toFun ≠ C₂.image f.toFun := h_f_ns C₁ C₂ h_adj
  refine h_L (F.image f.toFun) (C₁.image f.toFun) (C₂.image f.toFun) (C₂.image g.toFun)
    hfFC₁ hfC₁_max hfFC₂ hfC₂_max (Ne.symm hf_ne) hgFC₂ hgC₂_max
    (Ne.symm (h_agree ▸ h_g_ns C₁ C₂ h_adj))

private lemma mem_of_getLast?_eq_some_path
  {l : List α}
  {a : α}
-- given
  (h : l.getLast? = some a) :
-- imply
  a ∈ l := by
-- proof
  rw [List.getLast?_eq_some_iff] at h
  obtain ⟨ys, rfl⟩ := h
  simp

private lemma agree_image_along_chain_path
  [DecidableEq V]
  [DecidableEq W]
  {K : SimplicialComplex V}
  {L : SimplicialComplex W}
  {f g : Morphism K L}
  {s : List (Finset V)}
-- given
  (h_L : AtMostTwoChambers L)
  (h_f : f.IsChamberMap)
  (h_g : g.IsChamberMap)
  (h_fF : f.PreservesFacets)
  (h_gF : g.PreservesFacets)
  (h_f_ns : f.NonStutteringAdj)
  (h_g_ns : g.NonStutteringAdj)
  (h_compat : SubFaceCompatible f g)
  (h_ne : s ≠ [])
  (h_chain : List.IsChain K.Adjacent s)
  (h_all : ∀ C ∈ s, K.IsMaximal C)
  (h_agree : AgreeOnImage f g (s.head h_ne)) :
-- imply
  ∀ D ∈ s, AgreeOnImage f g D := by
-- proof
  induction s with
  | nil => exact absurd rfl h_ne
  | cons a tl ih =>
    intro D hD
    rw [List.mem_cons] at hD
    obtain rfl | hD := hD
    · exact h_agree
    ·
      cases tl
      ·
        simp at hD
      ·
        rename_i b rest
        rw [List.isChain_cons] at h_chain
        obtain ⟨hrel, hchain_tl⟩ := h_chain
        have hab : K.Adjacent a b := hrel b rfl
        have ha_max : K.IsMaximal a := h_all a List.mem_cons_self
        refine ih (List.cons_ne_nil b rest) hchain_tl
          (fun C h_C => h_all C (List.mem_cons_of_mem a h_C))
          (agree_image_next_chamber_path h_L h_f h_g h_fF h_gF h_f_ns h_g_ns h_compat
            hab ha_max h_agree) D hD

private lemma uniqueness_lemma_32_path
  [DecidableEq V]
  [DecidableEq W]
  {K : ChamberComplex V}
  {L : SimplicialComplex W}
  {f g : Morphism K.toSimplicialComplex L}
  {C : Finset V}
-- given
  (h_L : AtMostTwoChambers L)
  (h_f : f.IsChamberMap)
  (h_g : g.IsChamberMap)
  (h_fF : f.PreservesFacets)
  (h_gF : g.PreservesFacets)
  (h_f_ns : f.NonStutteringAdj)
  (h_g_ns : g.NonStutteringAdj)
  (h_compat : SubFaceCompatible f g)
  (h_C : K.toSimplicialComplex.IsMaximal C)
  (h_agree : AgreeOnImage f g C) :
-- imply
  ∀ D, K.toSimplicialComplex.IsMaximal D → AgreeOnImage f g D := by
-- proof
  intro D hD
  obtain ⟨gal, hgal_head, hgal_last⟩ := K.gallery_connected C D h_C hD
  have hD_mem : D ∈ gal.chambers := mem_of_getLast?_eq_some_path hgal_last
  have h_ne : gal.chambers ≠ [] := by
    intro h; simp [h] at hgal_head
  rw [List.head?_eq_some_head h_ne] at hgal_head
  exact agree_image_along_chain_path h_L h_f h_g h_fF h_gF h_f_ns h_g_ns h_compat
    h_ne gal.adjacent_consecutive gal.all_maximal
    (Option.some_injective _ hgal_head ▸ h_agree) D hD_mem

private lemma image_eq_of_fixes_pointwise_path
  [DecidableEq V]
  {f : V → V}
  {C : Finset V}
-- given
  (h : ∀ v ∈ C, f v = v) :
-- imply
  C.image f = C := by
-- proof
  ext x
  simp only [Finset.mem_image]
  constructor
  ·
    rintro ⟨y, hy, rfl⟩
    rwa [h y hy]
  ·
    intro hx
    exact ⟨x, hx, h x hx⟩

private lemma fixes_pointwise_of_facet_and_image_path
  [DecidableEq V]
  {f : V → V}
  {C F : Finset V}
-- given
  (h_FC : F ⊆ C)
  (h_card : (C \ F).card = 1)
  (h_fixF : ∀ v ∈ F, f v = v)
  (h_img : C.image f = C) :
-- imply
  ∀ v ∈ C, f v = v := by
-- proof
  intro v hv
  obtain hvF | hvF := Classical.em (v ∈ F)
  · exact h_fixF v hvF
  ·
    have hv_diff : v ∈ C \ F := Finset.mem_sdiff.mpr ⟨hv, hvF⟩
    have hsingleton : C \ F = {v} := by
      rw [Finset.card_eq_one] at h_card
      obtain ⟨w, hw⟩ := h_card
      have : v = w := by
        rw [hw] at hv_diff
        simp at hv_diff
        exact hv_diff
      rwa [this]
    have hC_eq : C = F ∪ {v} := by
      ext x
      constructor
      ·
        intro hx
        simp only [Finset.mem_union, Finset.mem_singleton]
        obtain hxF | hxF := Classical.em (x ∈ F)
        ·
          left
          exact hxF
        ·
          right
          have : x ∈ C \ F := Finset.mem_sdiff.mpr ⟨hx, hxF⟩
          rw [hsingleton] at this
          simpa using this
      ·
        simp only [Finset.mem_union, Finset.mem_singleton]
        rintro (hx | rfl)
        · exact h_FC hx
        · exact hv
    rw [hC_eq, Finset.image_union, Finset.image_singleton] at h_img
    have hFimg : F.image f = F := image_eq_of_fixes_pointwise_path h_fixF
    rw [hFimg] at h_img
    have hv_mem : v ∈ F ∪ {f v} := by rw [h_img]; simp
    simp only [Finset.mem_union, Finset.mem_singleton] at hv_mem
    exact hv_mem.elim (fun h => absurd h hvF) Eq.symm

private lemma thin_fixes_next_chamber_path
  [DecidableEq V]
  {X : ChamberComplex V}
  {C₁ C₂ : Finset V}
  {f : Morphism X.toSimplicialComplex X.toSimplicialComplex}
-- given
  (h_thin : X.IsThin)
  (h_f : f.IsChamberMap)
  (h_fF : f.PreservesFacets)
  (h_adj : X.toSimplicialComplex.Adjacent C₁ C₂)
  (h_fix₁ : ∀ v ∈ C₁, f.toFun v = v)
  (h_ne : C₂.image f.toFun ≠ C₁) :
-- imply
  ∀ v ∈ C₂, f.toFun v = v := by
-- proof
  obtain ⟨hC₁max, hC₂max, hC₁C₂, F, hFC₁, hFC₂⟩ := h_adj
  have hF_sub_C₁ : F ⊆ C₁ := hFC₁.1.2.2
  have h_fixF : ∀ v ∈ F, f.toFun v = v := fun v hv => h_fix₁ v (hF_sub_C₁ hv)
  have hFimg : F.image f.toFun = F := image_eq_of_fixes_pointwise_path h_fixF
  have hfacet : X.toSimplicialComplex.IsFacet (F.image f.toFun) (C₂.image f.toFun) :=
    h_fF F C₂ hFC₂
  rw [hFimg] at hfacet
  have hfC₂max : X.toSimplicialComplex.IsMaximal (C₂.image f.toFun) := h_f C₂ hC₂max
  have hthin_inst := h_thin F C₁ hFC₁ hC₁max
  obtain ⟨D, ⟨hDC₁, hFD, hDmax⟩, huniq⟩ := hthin_inst
  have hC₂_eq_D : C₂ = D := huniq C₂ ⟨hC₁C₂.symm, hFC₂, hC₂max⟩
  have hfC₂_eq_D : C₂.image f.toFun = D :=
    huniq (C₂.image f.toFun) ⟨h_ne, hfacet, hfC₂max⟩
  refine fixes_pointwise_of_facet_and_image_path hFC₂.1.2.2 hFC₂.2 h_fixF
    (by rw [hfC₂_eq_D, ← hC₂_eq_D])

private lemma fixes_along_chain_of_nonstuttering_path
  [DecidableEq V]
  {X : ChamberComplex V}
  {f : Morphism X.toSimplicialComplex X.toSimplicialComplex}
  {s : List (Finset V)}
-- given
  (h_thin : X.IsThin)
  (h_f : f.IsChamberMap)
  (h_fF : f.PreservesFacets)
  (h_ne : s ≠ [])
  (h_chain : List.IsChain X.toSimplicialComplex.Adjacent s)
  (h_all : ∀ C ∈ s, X.toSimplicialComplex.IsMaximal C)
  (h_fix_head : ∀ v ∈ s.head h_ne, f.toFun v = v)
  (h_ns : List.IsChain (· ≠ ·) (s.map (fun C => C.image f.toFun))) :
-- imply
  ∀ C ∈ s, ∀ v ∈ C, f.toFun v = v := by
-- proof
  induction s with
  | nil => exact absurd rfl h_ne
  | cons a tl ih =>
    intro C h_C
    rw [List.mem_cons] at h_C
    obtain rfl | h_C := h_C
    · exact h_fix_head
    ·
      cases tl
      ·
        simp at h_C
      ·
        rename_i b rest
        rw [List.isChain_cons] at h_chain
        obtain ⟨hrel, hchain_tl⟩ := h_chain
        have hab : X.toSimplicialComplex.Adjacent a b := hrel b rfl
        have hns_cons : List.IsChain (· ≠ ·)
          (a.image f.toFun :: (b :: rest).map (fun C => C.image f.toFun)) := h_ns
        rw [List.isChain_cons] at hns_cons
        obtain ⟨hrel_ns, hns_tl⟩ := hns_cons
        have hab_ns : a.image f.toFun ≠ b.image f.toFun := by
          have := hrel_ns (b.image f.toFun) rfl
          exact this
        have ha_img : a.image f.toFun = a := image_eq_of_fixes_pointwise_path h_fix_head
        have hne_ba : b.image f.toFun ≠ a := by
          intro h
          rw [← ha_img] at h
          exact hab_ns h.symm
        refine ih (List.cons_ne_nil b rest) hchain_tl
          (fun D hD => h_all D (List.mem_cons_of_mem a hD))
          (thin_fixes_next_chamber_path h_thin h_f h_fF hab h_fix_head hne_ba)
          hns_tl C h_C

private lemma uniqueness_lemma_book_path
  [DecidableEq V]
  {X : ChamberComplex V}
  {f : Morphism X.toSimplicialComplex X.toSimplicialComplex}
  {C₀ : Finset V}
  {γ : Gallery X.toSimplicialComplex}
-- given
  (h_thin : X.IsThin)
  (h_f : f.IsChamberMap)
  (h_fF : f.PreservesFacets)
  (h_fix : ∀ v ∈ C₀, f.toFun v = v)
  (h_start : γ.chambers.head? = some C₀) :
-- imply
  GalleryStuttersUnder γ.chambers f.toFun ∨ FixesAllPointwise γ.chambers f.toFun := by
-- proof
  obtain h_ns | h_ns := Classical.em
    (List.IsChain (· ≠ ·) (γ.chambers.map (fun C => C.image f.toFun)))
  ·
    right
    have h_ne : γ.chambers ≠ [] := by
      intro h; simp [h] at h_start
    have hhead_eq : γ.chambers.head h_ne = C₀ := by
      rw [List.head?_eq_some_head h_ne] at h_start
      exact Option.some_injective _ h_start
    intro C h_C v hv
    exact fixes_along_chain_of_nonstuttering_path h_thin h_f h_fF
      h_ne γ.adjacent_consecutive γ.all_maximal
      (hhead_eq ▸ h_fix) h_ns C h_C v hv
  ·
    left
    exact h_ns

private lemma thin_fixes_next_chamber_no_pfacets_path
  [DecidableEq V]
  {X : ChamberComplex V}
  {C₁ C₂ : Finset V}
  {f : Morphism X.toSimplicialComplex X.toSimplicialComplex}
-- given
  (h_thin : X.IsThin)
  (h_f : f.IsChamberMap)
  (h_adj : X.toSimplicialComplex.Adjacent C₁ C₂)
  (h_fix₁ : ∀ v ∈ C₁, f.toFun v = v)
  (h_ne : C₂.image f.toFun ≠ C₁) :
-- imply
  ∀ v ∈ C₂, f.toFun v = v := by
-- proof
  obtain ⟨hC₁max, hC₂max, hC₁C₂, F, hFC₁, hFC₂⟩ := h_adj
  have hF_sub_C₁ : F ⊆ C₁ := hFC₁.1.2.2
  have h_fixF : ∀ v ∈ F, f.toFun v = v := fun v hv => h_fix₁ v (hF_sub_C₁ hv)
  have hF_sub_C₂ : F ⊆ C₂ := hFC₂.1.2.2
  have hF_sub_fC₂ : F ⊆ C₂.image f.toFun := by
    intro v hv
    simp only [Finset.mem_image]
    exact ⟨v, hF_sub_C₂ hv, h_fixF v hv⟩
  have hfC₂max : X.toSimplicialComplex.IsMaximal (C₂.image f.toFun) := h_f C₂ hC₂max
  have hfC₂_facet : X.toSimplicialComplex.IsFacet F (C₂.image f.toFun) := by
    constructor
    · exact ⟨hFC₁.1.1, hfC₂max.1, hF_sub_fC₂⟩
    ·
      have h1 : (C₂ \ F).card = 1 := hFC₂.2
      have h2 : C₂.card = F.card + 1 := by
        have := Finset.card_sdiff_add_card_eq_card hF_sub_C₂; omega
      have h3 : (C₂.image f.toFun).card ≤ C₂.card := Finset.card_image_le
      have h4 : F.card ≤ (C₂.image f.toFun).card := Finset.card_le_card hF_sub_fC₂
      have h5 : (C₂.image f.toFun).card = F.card ∨
        (C₂.image f.toFun).card = F.card + 1 := by omega
      obtain h5 | h5 := h5
      ·
        exfalso
        have hfC₂_eq_F : C₂.image f.toFun = F :=
          (Finset.eq_of_subset_of_card_le hF_sub_fC₂ (by omega)).symm
        rw [hfC₂_eq_F] at hfC₂max
        rw [hfC₂max.2 C₁ hC₁max.1 hF_sub_C₁] at hFC₁
        have : (C₁ \ C₁).card = 1 := hFC₁.2
        simp at this
      ·
        have := Finset.card_sdiff_add_card_eq_card hF_sub_fC₂; omega
  have hthin_inst := h_thin F C₁ hFC₁ hC₁max
  obtain ⟨D, ⟨hDC₁, hFD, hDmax⟩, huniq⟩ := hthin_inst
  have hC₂_eq_D : C₂ = D := huniq C₂ ⟨hC₁C₂.symm, hFC₂, hC₂max⟩
  have hfC₂_eq_D : C₂.image f.toFun = D :=
    huniq (C₂.image f.toFun) ⟨h_ne, hfC₂_facet, hfC₂max⟩
  refine fixes_pointwise_of_facet_and_image_path hFC₂.1.2.2 hFC₂.2 h_fixF
    (by rw [hfC₂_eq_D, ← hC₂_eq_D])

private lemma fixes_along_chain_no_pfacets_path
  [DecidableEq V]
  {X : ChamberComplex V}
  {f : Morphism X.toSimplicialComplex X.toSimplicialComplex}
  {s : List (Finset V)}
-- given
  (h_thin : X.IsThin)
  (h_f : f.IsChamberMap)
  (h_ne : s ≠ [])
  (h_chain : List.IsChain X.toSimplicialComplex.Adjacent s)
  (h_all : ∀ C ∈ s, X.toSimplicialComplex.IsMaximal C)
  (h_fix_head : ∀ v ∈ s.head h_ne, f.toFun v = v)
  (h_ns : List.IsChain (· ≠ ·) (s.map (fun C => C.image f.toFun))) :
-- imply
  ∀ C ∈ s, ∀ v ∈ C, f.toFun v = v := by
-- proof
  induction s with
  | nil => exact absurd rfl h_ne
  | cons a tl ih =>
    intro C h_C
    rw [List.mem_cons] at h_C
    obtain rfl | h_C := h_C
    · exact h_fix_head
    ·
      cases tl
      ·
        simp at h_C
      ·
        rename_i b rest
        rw [List.isChain_cons] at h_chain
        obtain ⟨hrel, hchain_tl⟩ := h_chain
        have hab : X.toSimplicialComplex.Adjacent a b := hrel b rfl
        have hns_cons : List.IsChain (· ≠ ·)
          (a.image f.toFun :: (b :: rest).map (fun C => C.image f.toFun)) := h_ns
        rw [List.isChain_cons] at hns_cons
        obtain ⟨hrel_ns, hns_tl⟩ := hns_cons
        have hab_ns : a.image f.toFun ≠ b.image f.toFun := by
          have := hrel_ns (b.image f.toFun) rfl
          exact this
        have ha_img : a.image f.toFun = a := image_eq_of_fixes_pointwise_path h_fix_head
        have hne_ba : b.image f.toFun ≠ a := by
          intro h
          rw [← ha_img] at h
          exact hab_ns h.symm
        refine ih (List.cons_ne_nil b rest) hchain_tl
          (fun D hD => h_all D (List.mem_cons_of_mem a hD))
          (thin_fixes_next_chamber_no_pfacets_path h_thin h_f hab h_fix_head hne_ba)
          hns_tl C h_C

private lemma uniqueness_lemma_path
  [DecidableEq V]
  {X : ChamberComplex V}
  {f : Morphism X.toSimplicialComplex X.toSimplicialComplex}
  {C₀ : Finset V}
  {γ : Gallery X.toSimplicialComplex}
-- given
  (h_thin : X.IsThin)
  (h_f : f.IsChamberMap)
  (h_fix : ∀ v ∈ C₀, f.toFun v = v)
  (h_start : γ.chambers.head? = some C₀) :
-- imply
  GalleryStuttersUnder γ.chambers f.toFun ∨ FixesAllPointwise γ.chambers f.toFun := by
-- proof
  obtain h_ns | h_ns := Classical.em
    (List.IsChain (· ≠ ·) (γ.chambers.map (fun C => C.image f.toFun)))
  ·
    right
    have h_ne : γ.chambers ≠ [] := by
      intro h; simp [h] at h_start
    have hhead_eq : γ.chambers.head h_ne = C₀ := by
      rw [List.head?_eq_some_head h_ne] at h_start
      exact Option.some_injective _ h_start
    intro C h_C v hv
    exact fixes_along_chain_no_pfacets_path h_thin h_f
      h_ne γ.adjacent_consecutive γ.all_maximal
      (hhead_eq ▸ h_fix) h_ns C h_C v hv
  ·
    left
    exact h_ns

private lemma mem_of_getLast_eq_path {l : List α} {a : α}
-- given
  (h : l.getLast? = some a) :
-- imply
  a ∈ l :=
-- proof
  mem_of_getLast?_eq_some_path h

/--
[agreeOn_imp_agreeOnImage](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Uniqueness.lean)
-/
public abbrev agreeOn_imp_agreeOnImage
  [DecidableEq V]
  [DecidableEq W]
  {K : SimplicialComplex V}
  {L : SimplicialComplex W}
  {f g : Morphism K L}
  {C : Finset V}
  (h : AgreeOn f g C) :
  AgreeOnImage f g C :=
  main h

public abbrev agree_image_next_chamber
  [DecidableEq V]
  [DecidableEq W]
  {K : SimplicialComplex V}
  {L : SimplicialComplex W}
  {C₁ C₂ : Finset V}
  (hL : AtMostTwoChambers L)
  (f g : Morphism K L)
  (hf : f.IsChamberMap)
  (hg : g.IsChamberMap)
  (hfF : f.PreservesFacets)
  (hgF : g.PreservesFacets)
  (hf_ns : f.NonStutteringAdj)
  (hg_ns : g.NonStutteringAdj)
  (hcompat : SubFaceCompatible f g)
  (hadj : K.Adjacent C₁ C₂)
  (hC₁_max : K.IsMaximal C₁)
  (hagree : AgreeOnImage f g C₁) :
  AgreeOnImage f g C₂ :=
  agree_image_next_chamber_path hL hf hg hfF hgF hf_ns hg_ns hcompat hadj hC₁_max hagree

public abbrev mem_of_getLast?_eq_some {α : Type*} {l : List α} {a : α}
  (h : l.getLast? = some a) : a ∈ l :=
  mem_of_getLast?_eq_some_path h

public abbrev agree_image_along_chain
  [DecidableEq V]
  [DecidableEq W]
  {K : SimplicialComplex V}
  {L : SimplicialComplex W}
  (hL : AtMostTwoChambers L)
  (f g : Morphism K L)
  (hf : f.IsChamberMap)
  (hg : g.IsChamberMap)
  (hfF : f.PreservesFacets)
  (hgF : g.PreservesFacets)
  (hf_ns : f.NonStutteringAdj)
  (hg_ns : g.NonStutteringAdj)
  (hcompat : SubFaceCompatible f g)
  (cs : List (Finset V))
  (hne : cs ≠ [])
  (hchain : List.IsChain K.Adjacent cs)
  (hall : ∀ C ∈ cs, K.IsMaximal C)
  (hagree : AgreeOnImage f g (cs.head hne)) :
  ∀ D ∈ cs, AgreeOnImage f g D :=
  agree_image_along_chain_path hL hf hg hfF hgF hf_ns hg_ns hcompat hne hchain hall hagree

public abbrev uniqueness_lemma_32
  [DecidableEq V]
  [DecidableEq W]
  {K : ChamberComplex V}
  {L : SimplicialComplex W}
  {f g : Morphism K.toSimplicialComplex L}
  {C : Finset V}
  (hL : AtMostTwoChambers L)
  (hf : f.IsChamberMap)
  (hg : g.IsChamberMap)
  (hfF : f.PreservesFacets)
  (hgF : g.PreservesFacets)
  (hf_ns : f.NonStutteringAdj)
  (hg_ns : g.NonStutteringAdj)
  (hcompat : SubFaceCompatible f g)
  (hC : K.toSimplicialComplex.IsMaximal C)
  (hagree : AgreeOnImage f g C) :
  ∀ D, K.toSimplicialComplex.IsMaximal D → AgreeOnImage f g D :=
  uniqueness_lemma_32_path hL hf hg hfF hgF hf_ns hg_ns hcompat hC hagree

public abbrev image_eq_of_fixes_pointwise
  [DecidableEq V]
  {f : V → V}
  {C : Finset V}
  (h : ∀ v ∈ C, f v = v) :
  C.image f = C :=
  image_eq_of_fixes_pointwise_path h

public abbrev fixes_pointwise_of_facet_and_image
  [DecidableEq V]
  {f : V → V}
  {C F : Finset V}
  (hFC : F ⊆ C)
  (hcard : (C \ F).card = 1)
  (hfixF : ∀ v ∈ F, f v = v)
  (himg : C.image f = C) :
  ∀ v ∈ C, f v = v :=
  fixes_pointwise_of_facet_and_image_path hFC hcard hfixF himg

public abbrev thin_fixes_next_chamber
  [DecidableEq V]
  {X : ChamberComplex V}
  {C₁ C₂ : Finset V}
  (hthin : X.IsThin)
  (f : Morphism X.toSimplicialComplex X.toSimplicialComplex)
  (hf : f.IsChamberMap)
  (hfF : f.PreservesFacets)
  (hadj : X.toSimplicialComplex.Adjacent C₁ C₂)
  (hfix₁ : ∀ v ∈ C₁, f.toFun v = v)
  (hne : C₂.image f.toFun ≠ C₁) :
  ∀ v ∈ C₂, f.toFun v = v :=
  thin_fixes_next_chamber_path hthin hf hfF hadj hfix₁ hne

public abbrev fixes_along_chain_of_nonstuttering
  [DecidableEq V]
  {X : ChamberComplex V}
  (hthin : X.IsThin)
  (f : Morphism X.toSimplicialComplex X.toSimplicialComplex)
  (hf : f.IsChamberMap)
  (hfF : f.PreservesFacets)
  (cs : List (Finset V))
  (hne : cs ≠ [])
  (hchain : List.IsChain X.toSimplicialComplex.Adjacent cs)
  (hall : ∀ C ∈ cs, X.toSimplicialComplex.IsMaximal C)
  (hfix_head : ∀ v ∈ cs.head hne, f.toFun v = v)
  (hns : List.IsChain (· ≠ ·) (cs.map (fun C => C.image f.toFun))) :
  ∀ C ∈ cs, ∀ v ∈ C, f.toFun v = v :=
  fixes_along_chain_of_nonstuttering_path hthin hf hfF hne hchain hall hfix_head hns

public abbrev uniqueness_lemma_book
  [DecidableEq V]
  {X : ChamberComplex V}
  {f : Morphism X.toSimplicialComplex X.toSimplicialComplex}
  {C₀ : Finset V}
  {γ : Gallery X.toSimplicialComplex}
  (hthin : X.IsThin)
  (hf : f.IsChamberMap)
  (hfF : f.PreservesFacets)
  (_ : X.toSimplicialComplex.IsMaximal C₀)
  (hfix : ∀ v ∈ C₀, f.toFun v = v)
  (hstart : γ.chambers.head? = some C₀) :
  GalleryStuttersUnder γ.chambers f.toFun ∨ FixesAllPointwise γ.chambers f.toFun :=
  uniqueness_lemma_book_path hthin hf hfF hfix hstart

public abbrev thin_fixes_next_chamber_no_pfacets
  [DecidableEq V]
  {X : ChamberComplex V}
  {C₁ C₂ : Finset V}
  (hthin : X.IsThin)
  (f : Morphism X.toSimplicialComplex X.toSimplicialComplex)
  (hf : f.IsChamberMap)
  (hadj : X.toSimplicialComplex.Adjacent C₁ C₂)
  (hfix₁ : ∀ v ∈ C₁, f.toFun v = v)
  (hne : C₂.image f.toFun ≠ C₁) :
  ∀ v ∈ C₂, f.toFun v = v :=
  thin_fixes_next_chamber_no_pfacets_path hthin hf hadj hfix₁ hne

public abbrev fixes_along_chain_no_pfacets
  [DecidableEq V]
  {X : ChamberComplex V}
  (hthin : X.IsThin)
  (f : Morphism X.toSimplicialComplex X.toSimplicialComplex)
  (hf : f.IsChamberMap)
  (cs : List (Finset V))
  (hne : cs ≠ [])
  (hchain : List.IsChain X.toSimplicialComplex.Adjacent cs)
  (hall : ∀ C ∈ cs, X.toSimplicialComplex.IsMaximal C)
  (hfix_head : ∀ v ∈ cs.head hne, f.toFun v = v)
  (hns : List.IsChain (· ≠ ·) (cs.map (fun C => C.image f.toFun))) :
  ∀ C ∈ cs, ∀ v ∈ C, f.toFun v = v :=
  fixes_along_chain_no_pfacets_path hthin hf hne hchain hall hfix_head hns

public abbrev SimplicialComplex.uniqueness_lemma
  [DecidableEq V]
  {X : ChamberComplex V}
  (hthin : X.IsThin)
  (f : Morphism X.toSimplicialComplex X.toSimplicialComplex)
  (hf : f.IsChamberMap)
  (C₀ : Finset V)
  (_ : X.toSimplicialComplex.IsMaximal C₀)
  (hfix : ∀ v ∈ C₀, f.toFun v = v)
  (γ : Gallery X.toSimplicialComplex)
  (hstart : γ.chambers.head? = some C₀) :
  GalleryStuttersUnder γ.chambers f.toFun ∨ FixesAllPointwise γ.chambers f.toFun :=
  uniqueness_lemma_path hthin hf hfix hstart

public abbrev mem_of_getLast_eq {α : Type*} {l : List α} {a : α}
  (h : l.getLast? = some a) :
  a ∈ l :=
  mem_of_getLast_eq_path h


-- created on 2026-10-24
-- updated on 2026-12-21
