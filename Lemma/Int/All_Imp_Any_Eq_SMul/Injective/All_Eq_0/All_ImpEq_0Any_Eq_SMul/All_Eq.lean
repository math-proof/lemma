import Initialize.Tactic.Attr.Basic


/--
[IharaLemma_resInj_of_reduction](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_IharaLemma_resInj_of_reduction.lean)
-/
@[path]
private lemma main
  [CommRing R]
  {V L h₀ h₁ : Type*} [AddCommGroup V] [Module R V] [AddCommGroup L] [Module R L] [AddCommGroup h₀] [Module R h₀] [AddCommGroup h₁] [Module R h₁]
  {ϖ : R}
  {f : V →ₗ[R] L}
  {h₂ : V →ₗ[R] h₀}
  {h₃ : L →ₗ[R] h₁}
  {h₄ : h₀ →ₗ[R] h₁}
-- given
  (h₅ : ∀ v, h₃ (f v) = h₄ (h₂ v))
  (h₆ : ∀ v, h₂ v = 0 → ∃ v₁, v = ϖ • v₁)
  (h₇ : ∀ x : L, h₃ (ϖ • x) = 0)
  (h₈ : Function.Injective h₄) :
-- imply
  ∀ (v : V) (x : L), f v = ϖ • x → ∃ v₁ : V, v = ϖ • v₁ := by
-- proof
  intro v x h
  apply h₆
  apply h₈
  rw [← h₅, h, h₇, map_zero]


-- created on 2026-10-05
-- updated on 2026-12-30
