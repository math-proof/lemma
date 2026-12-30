import Initialize.Tactic.Attr.Basic


/--
[Polynomial_dvd_of_monic_of_map_eq_prod_X_sub_C_of_forall_eval_eq_zero](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Polynomial_dvd_of_monic_of_map_eq_prod_X_sub_C_of_forall_eval_eq_zero.lean)
-/
@[path]
private lemma main
  [Fintype ι] [DecidableEq ι]
  {T : Type u} [CommRing T]
  {S : Type v} [CommRing S]
  {f : T →+* S}
  {r : ι → S}
  {F : Polynomial T}
-- given
  (h₀ : Function.Injective f)
  (h : Polynomial T)
  (h₁ : h.Monic)
  (h₂ : h.map f = ∏ i, (Polynomial.X - Polynomial.C (r i)))
  (h₃ : ∀ i j, i ≠ j → IsUnit (r i - r j))
  (h₄ : ∀ i, (F.map f).eval (r i) = 0) :
-- imply
  h ∣ F := by
-- proof
  classical

  have hdvdS : h.map f ∣ F.map f := by
    rw [h₂]
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (h₃ i j hij)
    · intro i _
      exact Polynomial.dvd_iff_isRoot.mpr (h₄ i)

  have hR : F %ₘ h = 0 := by
    apply Polynomial.map_injective f h₀
    rw [Polynomial.map_modByMonic f h₁, Polynomial.map_zero]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (h₁.map f)).mpr hdvdS
  exact (Polynomial.modByMonic_eq_zero_iff_dvd h₁).mp hR


-- created on 2026-10-05
-- updated on 2026-12-30
