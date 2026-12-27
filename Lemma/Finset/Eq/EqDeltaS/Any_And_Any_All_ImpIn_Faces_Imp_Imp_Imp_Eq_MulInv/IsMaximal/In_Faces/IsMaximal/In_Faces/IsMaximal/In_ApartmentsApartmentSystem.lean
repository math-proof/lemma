import Structure.v1.Atlas.Buildings.code.Building.Basic.Part2
open Finset


/--
[delta_injective_in_apt_generic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/StrongIsoExtHelper.lean)
-/
@[path]
private lemma main
  [DecidableEq V]
  [Group W]
  {b : Building V}
  {delta : Finset V → Finset V → W}
  {A : SimplicialComplex V}
  {C D₁ D₂ : Finset V}
-- given
  (h_A : A ∈ b.apartmentSystem.apartments)
  (h_C : A.IsMaximal C)
  (h_D₁_mem : D₁ ∈ A.faces)
  (h_D₁ : A.IsMaximal D₁)
  (h_D₂_mem : D₂ ∈ A.faces)
  (h_D₂ : A.IsMaximal D₂)
  (h_delta_compat : ∃ (B_idx : Type) (M : CoxeterMatrix B_idx) (φ : Finset V → M.Group), (∀ C, A.IsMaximal C → ∀ D, A.IsMaximal D → φ C = φ D → C = D) ∧ ∃ iso : W ≃* M.Group, ∀ C D, C ∈ A.faces → A.IsMaximal C → D ∈ A.faces → A.IsMaximal D → iso (delta C D) = (φ C)⁻¹ * φ D)
  (h_eq : delta C D₁ = delta C D₂) :
-- imply
  D₁ = D₂ := by
-- proof
  let _ := h_A
  obtain ⟨B_idx, M, φ, hφ_inj, iso, h_compat⟩ := h_delta_compat
  have h1 : iso (delta C D₁) = iso (delta C D₂) := by rw [h_eq]
  rw [h_compat C D₁ h_C.1 h_C h_D₁_mem h_D₁,
    h_compat C D₂ h_C.1 h_C h_D₂_mem h_D₂] at h1
  exact hφ_inj D₁ h_D₁ D₂ h_D₂ (mul_left_cancel h1)

alias delta_injective_in_apt_generic := main

-- Any $\delta$-preserving retraction $\bar\rho$ which fixes the apartment
-- agrees on $Y$ with any other $\delta$-preserving partial map $f$.


-- created on 2026-10-24
