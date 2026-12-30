import Initialize.Tactic.Attr.Basic


/--
[IharaLemma_square_localized](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_IharaLemma_square_localized.lean)
-/
@[path]
private lemma main
  [CommRing R]
  {S : Submonoid R}
  {V h₀ V' h₁ L L' h₂ h₃ : Type*} [AddCommGroup V] [Module R V] [AddCommGroup h₀] [Module R h₀] [AddCommGroup V'] [Module R V'] [AddCommGroup h₁] [Module R h₁] [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L'] [AddCommGroup h₂] [Module R h₂] [AddCommGroup h₃] [Module R h₃]
  {f : V →ₗ[R] L}
  {h₄ : V →ₗ[R] h₀}
  {h₅ : L →ₗ[R] h₂}
  {h₆ : h₀ →ₗ[R] h₂}
  {h₇ : V →ₗ[R] V'} [IsLocalizedModule S h₇]
  {h₈ : h₀ →ₗ[R] h₁} [IsLocalizedModule S h₈]
  {h₉ : L →ₗ[R] L'}
  {u : h₂ →ₗ[R] h₃} [IsLocalizedModule S u]
  {f' : V' →ₗ[R] L'}
  {w : V' →ₗ[R] h₁}
  {z : L' →ₗ[R] h₃}
  {t : h₁ →ₗ[R] h₃}
-- given
  (p : ∀ v, h₅ (f v) = h₆ (h₄ v))
  (q : ∀ v, f' (h₇ v) = h₉ (f v))
  (r : ∀ v, w (h₇ v) = h₈ (h₄ v))
  (s : ∀ x, z (h₉ x) = u (h₅ x))
  (u₀ : ∀ y, t (h₈ y) = u (h₆ y)) :
-- imply
  ∀ v', z (f' v') = t (w v') := by
-- proof
  have h : z ∘ₗ f' = t ∘ₗ w := by
    apply IsLocalizedModule.linearMap_ext S h₇ u
    ext v
    simp only [LinearMap.comp_apply, q, s, p, ← u₀, r]
  intro v'
  exact LinearMap.congr_fun h v'


-- created on 2026-10-05
-- updated on 2026-12-30
