import Mathlib
import Initialize.Tactic.Attr.Basic
open scoped UpperHalfPlane MatrixGroups


/--
[UpperHalfPlane_periodic_comp_smul_of_conj_T_pow_mem](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_UpperHalfPlane_periodic_comp_smul_of_conj_T_pow_mem.lean)
-/
@[path]
private lemma main
  {Γ : Subgroup SL(2, ℤ)}
  {F : ℍ → ℂ}
  {σ : SL(2, ℤ)}
  {h : ℕ}
-- given
  (h_F : ∀ γ ∈ Γ, ∀ τ : ℍ, F (γ • τ) = F τ)
  (h_σ : σ * ModularGroup.T ^ h * σ⁻¹ ∈ Γ) :
-- imply
  Function.Periodic (fun z : ℂ => F (σ • UpperHalfPlane.ofComplex z)) h := by
-- proof
  intro w
  if hw : 0 < w.im then
  ·
    have hw' : 0 < (w + h).im := by simpa using hw
    simp only [UpperHalfPlane.ofComplex_apply_of_im_pos hw',
      UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    have key : (⟨w + h, hw'⟩ : ℍ) = ModularGroup.T ^ h • (⟨w, hw⟩ : ℍ) := by
      apply UpperHalfPlane.ext
      rw [← zpow_natCast, ModularGroup.coe_T_zpow_smul_eq]
      simp
    have := h_F _ h_σ (σ • (⟨w, hw⟩ : ℍ))
    rw [mul_smul, mul_smul, inv_smul_smul] at this
    rwa [key]
  else
    have hw' : (w + h).im ≤ 0 := by simpa using hw
    simp only [UpperHalfPlane.ofComplex_apply_of_im_nonpos hw',
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw)]


-- created on 2026-10-05
-- updated on 2026-12-17
