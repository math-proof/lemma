module
import all Def.v1.Atlas.Buildings.code.ChamberComplex.GalleryTypes.CoxeterProperties
public import Def.v1.Atlas.Buildings.code.Building.RetractionDef
public import Theorem.Finset.GalleryDist.le.Length.of.Connects
public import Def.v1.Atlas.Buildings.code.Building.Labels
public import Theorem.Finset.LabelMap.eq.ImageLabelMap.of.EqLabelMap_Head_ImageLabelMap_Head.IsChainAdjacent.Ne.All_EqLabelMap_ImageLabelMap
public import Theorem.Finset.EqImageRefl.of.Ne.EqImageToFun.EqImageToFun.IsMaximalToSimplicialComplex
public import Theorem.v1.Atlas.Buildings.code.Building.VertexActionHelper
set_option maxHeartbeats 0
open scoped Classical
set_option maxHeartbeats 0


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/UniqueRetraction.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-- A Coxeter complex has sufficient reversible foldings: every adjacent pair
of chambers is collapsed by a reversible folding. -/
theorem coxeter_3clause_hasSufficientReversibleFoldings
    {V : Type} [DecidableEq V]
    (cc : ChamberComplex V)
    (hThin : cc.IsThin)
    (B_idx : Type) (M : CoxeterMatrix B_idx) (φ : Finset V → M.Group)
    (hinj : ∀ C, cc.toSimplicialComplex.IsMaximal C →
      ∀ D, cc.toSimplicialComplex.IsMaximal D → φ C = φ D → C = D)
    (hsurj : ∀ w : M.Group, ∃ C, cc.toSimplicialComplex.IsMaximal C ∧ φ C = w)
    (hadj_fwd : ∀ C C', cc.toSimplicialComplex.Adjacent C C' →
      CoxeterComplex.ChamberAdjacent M (φ C) (φ C')) :
    ChamberComplex.HasSufficientReversibleFoldings cc := by sorry

/-- Convert a reversible folding to the associated wall reflection. -/
noncomputable def reversibleFolding_to_wallReflection
    {V : Type} [DecidableEq V]
    (cc : ChamberComplex V)
    (rf : Folding.ReversibleFolding cc) :
    Folding.ReversibleFolding.WallReflection cc := by sorry

/-- The conversion `reversibleFolding_to_wallReflection` recovers the
underlying reversible folding. -/
theorem reversibleFolding_to_wallReflection_rf
    {V : Type} [DecidableEq V]
    (cc : ChamberComplex V)
    (rf : Folding.ReversibleFolding cc) :
    (reversibleFolding_to_wallReflection cc rf).rf = rf := by sorry

/-- A Coxeter apartment has enough wall reflections: every pair of adjacent
chambers is exchanged by some wall reflection. -/
theorem coxeter_apt_wall_reflections

    {V : Type} [DecidableEq V]
    (cc : ChamberComplex V)
    (A : SimplicialComplex V)
    (hcc : cc.toSimplicialComplex = A)
    (hThin : cc.IsThin)
    (hCox : ∃ (B_idx : Type) (M : CoxeterMatrix B_idx) (φ : Finset V → M.Group),
      (∀ C, A.IsMaximal C → ∀ D, A.IsMaximal D → φ C = φ D → C = D) ∧
      (∀ w : M.Group, ∃ C, A.IsMaximal C ∧ φ C = w) ∧
      (∀ C C', A.Adjacent C C' → CoxeterComplex.ChamberAdjacent M (φ C) (φ C'))) :
    ∀ C D : Finset V, A.Adjacent C D →
      ∃ wr : Folding.ReversibleFolding.WallReflection cc, D.image wr.refl = C := by

  obtain ⟨B_idx, M, φ, hinj, hsurj, hadj_fwd⟩ := hCox

  have hinj' : ∀ C, cc.toSimplicialComplex.IsMaximal C →
      ∀ D, cc.toSimplicialComplex.IsMaximal D → φ C = φ D → C = D := by
    rw [hcc]; exact hinj
  have hsurj' : ∀ w : M.Group, ∃ C, cc.toSimplicialComplex.IsMaximal C ∧ φ C = w := by
    rw [hcc]; exact hsurj
  have hadj_fwd' : ∀ C C', cc.toSimplicialComplex.Adjacent C C' →
      CoxeterComplex.ChamberAdjacent M (φ C) (φ C') := by
    rw [hcc]; exact hadj_fwd

  have hSRF : ChamberComplex.HasSufficientReversibleFoldings cc :=
    coxeter_3clause_hasSufficientReversibleFoldings cc hThin B_idx M φ hinj' hsurj' hadj_fwd'

  intro C D hadj

  have hadj_cc : cc.toSimplicialComplex.Adjacent C D := by rw [hcc]; exact hadj

  obtain ⟨rf, hfC, hfD, _, _⟩ := hSRF C D hadj_cc

  set wr := reversibleFolding_to_wallReflection cc rf

  have hrf_eq : wr.rf = rf := reversibleFolding_to_wallReflection_rf cc rf

  refine ⟨wr, ?_⟩
  have hDmax : cc.toSimplicialComplex.IsMaximal D := by rw [hcc]; exact hadj.2.1
  have hfC' : C.image wr.rf.f.morph.toFun = C := by rw [hrf_eq]; exact hfC
  have hfD' : D.image wr.rf.f.morph.toFun = C := by rw [hrf_eq]; exact hfD
  have hne : C ≠ D := hadj.2.2.1
  exact wallReflection_maps_chamber (wr := wr) hDmax hfC' hfD' hne

variable {V : Type} [DecidableEq V]


/-- Strict inclusion is preserved by the image of an injective function on
finite sets. -/
theorem finset_image_ssubset_of_injective {f : V → V} (hf : Function.Injective f)
    {s t : Finset V} (h : s ⊂ t) : s.image f ⊂ t.image f := by
  constructor
  · exact Finset.image_subset_image h.1
  · intro heq
    apply h.2
    intro x hx
    have : f x ∈ s.image f := by
      apply heq
      exact Finset.mem_image_of_mem f hx
    rw [Finset.mem_image] at this
    obtain ⟨y, hy, hfy⟩ := this
    have := hf hfy; subst this; exact hy

/-- For any pair of chambers $C, D$ of an apartment $A$, there exists a
bijective vertex map (apartment automorphism) sending $C$ to $D$. -/
theorem apt_automorphism_sending_chamber
    (b : Building V)
    (A : SimplicialComplex V) (hA : A ∈ b.apartmentSystem.apartments)
    (C : Finset V) (hC : A.IsMaximal C)
    (D : Finset V) (hD : A.IsMaximal D) :
    ∃ (φ : V → V), Function.Bijective φ ∧
      (∀ s, s ∈ A.faces ↔ s.image φ ∈ A.faces) ∧
      D.image φ = C := by

  obtain ⟨B_idx, M, cc, hcc, φ, hinj, hsurj, hadj, hThin⟩ :=
    b.apartmentSystem.apt_is_coxeter A hA

  have hCox : ∃ (B_idx : Type) (M : CoxeterMatrix B_idx) (φ : Finset V → M.Group),
      (∀ C, A.IsMaximal C → ∀ D, A.IsMaximal D → φ C = φ D → C = D) ∧
      (∀ w : M.Group, ∃ C, A.IsMaximal C ∧ φ C = w) ∧
      (∀ C C', A.Adjacent C C' → CoxeterComplex.ChamberAdjacent M (φ C) (φ C')) :=
    ⟨B_idx, M, φ, hinj, hsurj, hadj⟩

  have hWR : ∀ C D : Finset V, A.Adjacent C D →
      ∃ wr : Folding.ReversibleFolding.WallReflection cc, D.image wr.refl = C :=
    coxeter_apt_wall_reflections cc A hcc hThin hCox

  exact ChamberComplex.apt_vertex_level_automorphism A cc hcc hWR C D hC hD

/-- A bijective vertex map between apartments that preserves the face
structure is label-preserving. -/
theorem bijective_face_iso_preserves_maximal
    {A A' : SimplicialComplex V} {φ : V → V} (hφ_bij : Function.Bijective φ)
    (hφ_faces : ∀ s, s ∈ A.faces ↔ s.image φ ∈ A'.faces)
    {s : Finset V} (hs : A.IsMaximal s) : A'.IsMaximal (s.image φ) := by
  constructor
  · exact (hφ_faces s).mp hs.1
  · intro t ht hsub


    set t₀ := t.preimage φ (hφ_bij.1.injOn) with ht₀_def
    have mem_t₀ : ∀ x, x ∈ t₀ ↔ φ x ∈ t := fun x => Finset.mem_preimage

    have ht₀_img : t₀.image φ = t := by
      ext z; constructor
      · rw [Finset.mem_image]; rintro ⟨w, hw, rfl⟩; exact (mem_t₀ w).mp hw
      · intro hz
        obtain ⟨w, rfl⟩ := hφ_bij.2 z
        exact Finset.mem_image_of_mem φ ((mem_t₀ w).mpr hz)

    have ht₀_face : t₀ ∈ A.faces := by
      rw [← ht₀_img] at ht; exact (hφ_faces t₀).mpr ht

    have hs_sub_t₀ : s ⊆ t₀ := by
      intro x hx; exact (mem_t₀ x).mpr (hsub (Finset.mem_image_of_mem φ hx))

    have hs_eq : s = t₀ := hs.2 t₀ ht₀_face hs_sub_t₀

    rw [← ht₀_img, ← hs_eq]

