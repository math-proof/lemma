import Initialize.Tactic.Attr.Basic


/--
[RingHom_eq_of_forall_exists_sub_mem_pow_of_comp_eq](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_RingHom_eq_of_forall_exists_sub_mem_pow_of_comp_eq.lean)
-/
@[path]
private lemma main
  {R h₀ S : Type} [CommRing R] [CommRing h₀] [CommRing S]
  {ι : R →+* h₀}
  {I : Ideal h₀}
  {J : Ideal S} [IsHausdorff J S]
  {G H : h₀ →+* S}
-- given
  (h₁ : ∀ (x : h₀) (n : ℕ), ∃ r : R, x - ι r ∈ I ^ n)
  (h₂ : ∀ x ∈ I, G x ∈ J)
  (h₃ : ∀ x ∈ I, H x ∈ J)
  (h : G.comp ι = H.comp ι) :
-- imply
  G = H := by
-- proof
  have hGn : ∀ (n : ℕ) (x : h₀), x ∈ I ^ n → G x ∈ J ^ n := by
    intro n x hx
    have h1 : Ideal.map G (I ^ n) ≤ J ^ n := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun y hy => h₂ y hy) n
    exact h1 (Ideal.mem_map_of_mem G hx)
  have hHn : ∀ (n : ℕ) (x : h₀), x ∈ I ^ n → H x ∈ J ^ n := by
    intro n x hx
    have h1 : Ideal.map H (I ^ n) ≤ J ^ n := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun y hy => h₃ y hy) n
    exact h1 (Ideal.mem_map_of_mem H hx)
  refine RingHom.ext fun x => ?_
  rw [← sub_eq_zero]
  refine IsHausdorff.haus ‹IsHausdorff J S› (G x - H x) fun n => ?_
  obtain ⟨r, hr⟩ := h₁ x n
  have hGH : G (ι r) = H (ι r) := by
    have := congrArg (fun f : R →+* S => f r) h
    simpa using this
  have hrew : G x - H x = G (x - ι r) - H (x - ι r) := by
    simp only [map_sub, hGH]; ring
  rw [hrew, SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  exact Ideal.sub_mem _ (hGn n _ hr) (hHn n _ hr)


-- created on 2026-10-05
-- updated on 2027-01-01
