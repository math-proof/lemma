module

public import Mathlib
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
open CombinatorialGeometry
open scoped Classical

public section

/--
[apt_adj_lifts_to_bldg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/CombinatorialGeometry/PrescribedGallery.lean)
-/
theorem apt_adj_lifts_to_bldg
  [DecidableEq V]
  {b : Building V}
  {A : SimplicialComplex V}
  {C D : Finset V}
-- given
  (hA : A ∈ b.apartmentSystem.apartments)
  (_hC : C ∈ A.faces)
  (_hD : D ∈ A.faces)
  (hadj : A.Adjacent C D) :
-- imply
  b.toSimplicialComplex.Adjacent C D := by
-- proof
  obtain ⟨hCmax_A, hDmax_A, hne, F, hFC, hFD⟩ := hadj
  have hCmax_bldg := b.apartmentSystem.maximal_in_apt_is_maximal A hA C hCmax_A
  have hDmax_bldg := b.apartmentSystem.maximal_in_apt_is_maximal A hA D hDmax_A
  have hFC_bldg : b.toSimplicialComplex.IsFacet F C :=
    ⟨⟨b.apartmentSystem.sub A hA hFC.1.1,
      b.apartmentSystem.sub A hA hFC.1.2.1, hFC.1.2.2⟩, hFC.2⟩
  have hFD_bldg : b.toSimplicialComplex.IsFacet F D :=
    ⟨⟨b.apartmentSystem.sub A hA hFD.1.1,
      b.apartmentSystem.sub A hA hFD.1.2.1, hFD.1.2.2⟩, hFD.2⟩
  exact ⟨hCmax_bldg, hDmax_bldg, hne, F, hFC_bldg, hFD_bldg⟩


public theorem apt_chain_of_length
  [DecidableEq V]
  {A : SimplicialComplex V}
  {C : Finset V}
  {n : ℕ}
-- given
  (h_has_adj : ∀ C, A.IsMaximal C → ∃ D, A.Adjacent C D)
  (hC : C ∈ A.faces)
  (hCmax : A.IsMaximal C) :
-- imply
  ∃ (cs : List (Finset V)), cs.head? = some C ∧ cs.length = n + 1 ∧ (∀ E ∈ cs, E ∈ A.faces) ∧ List.IsChain A.Adjacent cs := by
-- proof
  induction n generalizing C with
  | zero =>
    exact ⟨[C], rfl, rfl,
      fun E hE => by simp at hE; rw [hE]; exact hC,
      List.IsChain.singleton C⟩
  | succ n ih =>
    obtain ⟨D, hAdj_CD⟩ := h_has_adj C hCmax
    have hDmax : A.IsMaximal D := hAdj_CD.2.1
    have hD : D ∈ A.faces := hDmax.1
    obtain ⟨cs_tail, hhead_tail, hlen_tail, hmem_tail, hchain_tail⟩ :=
      ih hD hDmax
    refine ⟨C :: cs_tail, rfl, ?_, ?_, ?_⟩
    ·
      simp [hlen_tail]
    ·
      intro E hE
      simp only [List.mem_cons] at hE
      obtain rfl | hE := hE
      · exact hC
      · exact hmem_tail E hE
    ·
      cases cs_tail with
      | nil => simp at hlen_tail
      | cons D' rest =>
        simp at hhead_tail
        rw [hhead_tail] at hchain_tail ⊢
        exact List.IsChain.cons_cons hAdj_CD hchain_tail


public theorem mk_prescribed_gallery_hyp
  [DecidableEq V]
  {b : Building V}
-- given
  (h_apt_has_adj : ∀ A ∈ b.apartmentSystem.apartments, ∀ C, A.IsMaximal C → ∃ D, A.Adjacent C D) :
-- imply
  PrescribedGalleryHypotheses b where
  apt_gallery_of_type := by
-- proof
    intro A hA C hC hCmax τ
    exact apt_chain_of_length (n := τ.length) (h_apt_has_adj A hA) hC hCmax
  apt_adj_implies_bldg_adj := by
    intro A hA C D hC hD hadj
    exact apt_adj_lifts_to_bldg hA hC hD hadj


-- created on 2026-10-24
