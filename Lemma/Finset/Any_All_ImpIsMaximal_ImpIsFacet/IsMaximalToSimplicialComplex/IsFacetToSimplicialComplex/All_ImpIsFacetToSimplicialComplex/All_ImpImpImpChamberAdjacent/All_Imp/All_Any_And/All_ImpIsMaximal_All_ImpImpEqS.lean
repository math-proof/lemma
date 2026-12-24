import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.Buildings.code.ChamberComplex.CoxeterComplex
open List
open scoped Classical


/--
[coxeterComplex_facet_generator](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/GalleryTypes/CoxeterFolding.lean)
-/
@[path]
private lemma main
  [DecidableEq V]
  {K : ChamberComplex V}
  {M : CoxeterMatrix B}
  {φ : Finset V → M.Group}
  {F C : Finset V}
-- given
  (h₀ : ∀ C, K.toSimplicialComplex.IsMaximal C → ∀ D, K.toSimplicialComplex.IsMaximal D → φ C = φ D → C = D)
  (h₁ : ∀ w : M.Group, ∃ C, K.toSimplicialComplex.IsMaximal C ∧ φ C = w)
  (h₂ : ∀ C C', K.toSimplicialComplex.Adjacent C C' → CoxeterComplex.ChamberAdjacent M (φ C) (φ C'))
  (h₃ : ∀ C C', K.toSimplicialComplex.IsMaximal C → K.toSimplicialComplex.IsMaximal C' → CoxeterComplex.ChamberAdjacent M (φ C) (φ C') → K.toSimplicialComplex.Adjacent C C')
  (h₄ : ∀ F C, K.toSimplicialComplex.IsFacet F C → K.toSimplicialComplex.IsMaximal C → ∃ D, D ≠ C ∧ K.toSimplicialComplex.IsMaximal D ∧ K.toSimplicialComplex.IsFacet F D)
  (h₅ : K.toSimplicialComplex.IsFacet F C)
  (h₆ : K.toSimplicialComplex.IsMaximal C) :
-- imply
  ∃ i : B, ∀ D, K.toSimplicialComplex.IsMaximal D → φ D = φ C * M.toCoxeterSystem.simple i → K.toSimplicialComplex.IsFacet F D := by
-- proof
  let _ := h₁
  let _ := h₃
  obtain ⟨D₀, hD₀_ne, hD₀_max, hFD₀⟩ := h₄ F C h₅ h₆
  have hAdj : K.toSimplicialComplex.Adjacent C D₀ :=
    ⟨h₆, hD₀_max, hD₀_ne.symm, F, h₅, hFD₀⟩
  have hCA := h₂ C D₀ hAdj
  obtain ⟨_, i, hi⟩ := hCA
  exact ⟨i, fun D hD_max hφD => by
    have hφ_eq : φ D = φ D₀ := by rw [hφD, hi]
    have hD_eq : D = D₀ := h₀ D hD_max D₀ hD₀_max hφ_eq
    rwa [hD_eq]⟩


-- created on 2026-10-24
-- updated on 2026-12-23

open Nat
