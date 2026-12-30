import Initialize.Tactic.Attr.Basic


/--
[IharaLemma_resKer_localized](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_IharaLemma_resKer_localized.lean)
-/
@[path]
private lemma main
  [CommRing R]
  {S : Submonoid R}
  {V h₀ V' h₁ : Type*} [AddCommGroup V] [Module R V] [AddCommGroup h₀] [Module R h₀] [AddCommGroup V'] [Module R V'] [AddCommGroup h₁] [Module R h₁]
  {ϖ : R}
  {h₂ : V →ₗ[R] h₀}
  {h₃ : V →ₗ[R] V'} [IsLocalizedModule S h₃]
  {h₄ : h₀ →ₗ[R] h₁} [IsLocalizedModule S h₄]
  {h₅ : V' →ₗ[R] h₁}
-- given
  (h₆ : ∀ v, h₂ v = 0 → ∃ v₁, v = ϖ • v₁)
  (h₇ : ∀ v, h₅ (h₃ v) = h₄ (h₂ v)) :
-- imply
  ∀ v' : V', h₅ v' = 0 → ∃ v₁' : V', v' = ϖ • v₁' := by
-- proof
  intro v' hv'
  obtain ⟨⟨v, s⟩, hs⟩ := IsLocalizedModule.surj S h₃ v'
  have hs' : (s : R) • v' = h₃ v := by rw [← Submonoid.smul_def]; exact hs
  have h0 : h₄ (h₂ v) = 0 := by
    rw [← h₇, ← hs', map_smul, hv', smul_zero]
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff S h₄).mp h0
  rw [Submonoid.smul_def] at ht
  have ht' : h₂ ((t : R) • v) = 0 := by rw [map_smul, ht]
  obtain ⟨w, hw⟩ := h₆ _ ht'
  have key : ((t * s : S) : R) • v' = ϖ • h₃ w := by
    rw [Submonoid.coe_mul, mul_smul, hs', ← map_smul, hw, map_smul]
  obtain ⟨y, hy⟩ :=
    ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units h₃ (t * s))).2 (h₃ w)
  rw [Module.algebraMap_end_apply] at hy
  refine ⟨y, IsLocalizedModule.smul_injective h₃ (t * s) ?_⟩
  show (t * s) • v' = (t * s) • (ϖ • y)
  rw [Submonoid.smul_def, Submonoid.smul_def, key, smul_comm _ ϖ y, hy]


-- created on 2026-10-05
-- updated on 2026-12-30
