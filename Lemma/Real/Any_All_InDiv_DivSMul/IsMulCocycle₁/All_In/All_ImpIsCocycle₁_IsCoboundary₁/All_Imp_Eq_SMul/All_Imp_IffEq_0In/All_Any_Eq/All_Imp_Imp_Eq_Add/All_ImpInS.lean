import Mathlib
import Initialize.Tactic.Attr.Basic

open groupCohomology

/--
[groupCohomology_exists_div_mem_of_isMulCocycle1_of_presentation](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_groupCohomology_exists_div_mem_of_isMulCocycle1_of_presentation.lean)
-/
@[path]
private lemma main
  {G M P : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M] [AddCommGroup P] [SMul G P]
  {h₀ h₁ : Subgroup M}
  {π : M → P}
  {f : G → M}
-- given
  (h₂ : ∀ (g : G) (x : M), x ∈ h₀ → g • x ∈ h₀)
  (h₃ : ∀ x y, x ∈ h₀ → y ∈ h₀ → π (x * y) = π x + π y)
  (h₄ : ∀ p : P, ∃ x ∈ h₀, π x = p)
  (h₅ : ∀ x, x ∈ h₀ → (π x = 0 ↔ x ∈ h₁))
  (h₆ : ∀ (g : G) (x : M), x ∈ h₀ → π (g • x) = g • π x)
  (h₇ : ∀ f : G → P, IsCocycle₁ f → IsCoboundary₁ f)
  (h₈ : ∀ g, f g ∈ h₀)
  (h₉ : IsMulCocycle₁ f) :
-- imply
  ∃ a ∈ h₀, ∀ g, f g / (g • a / a) ∈ h₁ := by
-- proof
  have hπdiv : ∀ x y, x ∈ h₀ → y ∈ h₀ → π (x / y) = π x - π y := by
    intro x y hx hy
    have h := h₃ (x / y) y (h₀.div_mem hx hy) hy
    rw [div_mul_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hc : IsCocycle₁ (fun g => π (f g)) := by
    intro g h
    simp only
    rw [h₉ g h, h₃ _ _ (h₂ _ _ (h₈ h)) (h₈ g), h₆ _ _ (h₈ h)]
  obtain ⟨x, hx⟩ := h₇ _ hc
  obtain ⟨a, haF, rfl⟩ := h₄ x
  refine ⟨a, haF, fun g => ?_⟩
  have hga : g • a ∈ h₀ := h₂ g a haF
  rw [← h₅ _ (h₀.div_mem (h₈ g) (h₀.div_mem hga haF)), hπdiv _ _ (h₈ g) (h₀.div_mem hga haF),
    hπdiv _ _ hga haF, h₆ _ _ haF, hx g, sub_self]


-- created on 2026-10-05
-- updated on 2026-12-31
