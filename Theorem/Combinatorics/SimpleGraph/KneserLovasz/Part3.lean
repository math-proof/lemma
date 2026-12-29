module
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
public import Def.Combinatorics.SimpleGraph.KneserLovasz.Part4
public import Instance.DecidableRel.AdjKnG


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/KneserLovasz.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado
-/
/-!
# Kneser–Lovász theorem

For `0 < k` and `2 * k ≤ n`, the Kneser graph on the `k`-subsets of an
`n`-element set has chromatic number `n - 2 * k + 2`.
-/
namespace MathlibExt.Combinatorics.SimpleGraph.KneserLovaszWanted

open Finset

private theorem knNegLabel_invol_apply {n : ℕ} (l : Bool × Fin n) :
    knNegLabel (knNegLabel l) = l := by
  classical
  obtain ⟨b, i⟩ := l
  cases b <;> rfl

private theorem knMem_subset_top {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    {x : Finset (Bool × Fin n)} (hx : x ∈ σ) : x ⊆ knTop σ := by
  classical
  have h := Finset.le_sup (s := σ) (f := id) hx
  simpa [knTop] using h

private theorem knTop_sup_le {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    {m : Finset (Bool × Fin n)} (h : ∀ x ∈ σ, x ⊆ m) : knTop σ ⊆ m := by
  classical
  have h2 : σ.sup id ≤ m := by
    rw [Finset.sup_le_iff]
    intro b hb
    simpa using h b hb
  simpa [knTop] using h2

private theorem knChain_top_mem {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (h : knChain σ) : knTop σ ∈ σ := by
  classical
  obtain ⟨hne, _, hchain⟩ := h
  obtain ⟨m, hmσ, hmax⟩ := Finset.exists_max_image σ Finset.card hne
  have hsub : ∀ x ∈ σ, x ⊆ m := by
    intro x hx
    obtain hsub | hsub := hchain x hx m hmσ
    · exact hsub
    · have hle : x.card ≤ m.card := hmax x hx
      have hme : m = x := Finset.eq_of_subset_of_card_le hsub hle
      subst hme
      exact Subset.rfl
  have htop : knTop σ = m := by
    apply le_antisymm
    · exact knTop_sup_le σ hsub
    · exact knMem_subset_top σ hmσ
  rwa [htop]

private theorem knMem_negCell {n : ℕ} {x : Finset (Bool × Fin n)} {l : Bool × Fin n} :
    l ∈ knNegCell x ↔ ∃ m ∈ x, knNegLabel m = l := by
  classical
  simp [knNegCell, knNegLabelEmb]

private theorem knNegLabel_mem_negCell {n : ℕ} {x : Finset (Bool × Fin n)}
    {m : Bool × Fin n} (hm : m ∈ x) : knNegLabel m ∈ knNegCell x := by
  classical
  rw [knMem_negCell]
  exact ⟨m, hm, rfl⟩

private theorem knNegCell_invol {n : ℕ} (x : Finset (Bool × Fin n)) :
    knNegCell (knNegCell x) = x := by
  classical
  ext l
  simp only [knMem_negCell]
  constructor
  · rintro ⟨m, hm, hml⟩
    obtain ⟨m', hm', hm'm⟩ := hm
    have hme : m' = l := by
      have h1 : knNegLabel (knNegLabel m') = knNegLabel m :=
        congrArg knNegLabel hm'm
      rwa [knNegLabel_invol_apply, hml] at h1
    rwa [← hme]
  · intro hl
    exact ⟨knNegLabel l, ⟨l, hl, rfl⟩, knNegLabel_invol_apply l⟩

private theorem knNegCell_injective {n : ℕ} :
    Function.Injective (@knNegCell n) :=
  Function.Involutive.injective (fun x => knNegCell_invol x)

private theorem knNegCell_mono {n : ℕ} {x y : Finset (Bool × Fin n)}
    (h : x ⊆ y) : knNegCell x ⊆ knNegCell y := by
  classical
  intro l hl
  obtain ⟨m, hm, hml⟩ := knMem_negCell.mp hl
  rw [← hml]
  exact knNegLabel_mem_negCell (h hm)

private theorem knNegTop {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (h : knChain σ) :
    knTop (σ.image knNegCell) = knNegCell (knTop σ) := by
  classical
  apply le_antisymm
  · apply knTop_sup_le
    intro y hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    rw [← hxy]
    exact knNegCell_mono (knMem_subset_top σ hx)
  · have hmem : knNegCell (knTop σ) ∈ σ.image knNegCell :=
    Finset.mem_image.mpr ⟨knTop σ, knChain_top_mem σ h, rfl⟩
    exact knMem_subset_top _ hmem

private theorem knNegCell_card {n : ℕ} (x : Finset (Bool × Fin n)) :
    (knNegCell x).card = x.card := by
  classical
  simp [knNegCell]

theorem knNegCell_consistent {n : ℕ} {x : Finset (Bool × Fin n)}
    (hcons : knConsistent x) : knConsistent (knNegCell x) := by
  classical
  intro l hl hnl
  obtain ⟨m, hm, hml⟩ := knMem_negCell.mp hl
  obtain ⟨m', hm', hm'l⟩ := knMem_negCell.mp hnl
  have hme : m' = l := knNegLabel_inj hm'l
  have hmem : knNegLabel m ∈ x := by
    rw [hml]
    rw [hme] at hm'
    exact hm'
  exact hcons m hm hmem

theorem knNegChain {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (h : knChain σ) : knChain (σ.image knNegCell) := by
  classical
  obtain ⟨hne, hcons, hisch⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hne
    exact ⟨knNegCell x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    rw [← hxy]
    exact knNegCell_consistent (hcons x hx)
  · intro a ha b hb
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp ha
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hb
    rcases hisch x hx z hz with hsub | hsub
    · left
      rw [← hxy, ← hzy]
      exact knNegCell_mono hsub
    · right
      rw [← hxy, ← hzy]
      exact knNegCell_mono hsub

theorem knNegTight {n : ℕ} (σ : Finset (Finset (Bool × Fin n)))
    (L : Finset (Bool × Fin n) → Bool × Fin n) (hanti : knAntipodal L)
    (h : knTight σ L) (hne : ∀ x ∈ σ, x.Nonempty) :
    knTight (σ.image knNegCell) L := by
  classical
  obtain ⟨⟨hchain, hsub⟩, hcard⟩ := h
  have hchainI := knNegChain σ hchain
  have htopI : knTop (σ.image knNegCell) = knNegCell (knTop σ) :=
    knNegTop σ hchain
  have himgI : knImg (σ.image knNegCell) L = knNegCell (knImg σ L) := by
    ext ℓ
    constructor
    · intro hm
      obtain ⟨y, hy, hyl⟩ := Finset.mem_image.mp hm
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
      have hxL : L (knNegCell x) = knNegLabel (L x) :=
        hanti x (hchain.2.1 x hx) (hne x hx)
      rw [← hxy] at hyl
      rw [hxL] at hyl
      have hmem : knNegLabel (L x) ∈ knNegCell (knImg σ L) :=
        knNegLabel_mem_negCell (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      rwa [hyl] at hmem
    · intro hm
      obtain ⟨m, hm2, hml⟩ := knMem_negCell.mp hm
      obtain ⟨x, hx, hxm⟩ := Finset.mem_image.mp hm2
      have hxL : L (knNegCell x) = knNegLabel (L x) :=
        hanti x (hchain.2.1 x hx) (hne x hx)
      have hmemI : knNegCell x ∈ σ.image knNegCell :=
        Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have hmemL : L (knNegCell x) ∈ knImg (σ.image knNegCell) L :=
        Finset.mem_image.mpr ⟨knNegCell x, hmemI, rfl⟩
      rw [hxL, hxm, hml] at hmemL
      exact hmemL
  refine ⟨⟨hchainI, ?_⟩, ?_⟩
  · rw [htopI, himgI]
    exact knNegCell_mono hsub
  · rw [htopI, knNegCell_card,
      Finset.card_image_of_injective σ knNegCell_injective]
    exact hcard

end MathlibExt.Combinatorics.SimpleGraph.KneserLovaszWanted
