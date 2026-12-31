import Initialize.Tactic.Attr.Basic


/--
[Matrix_isUnit_of_isUnit_map_of_le_jacobson_bot](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Matrix_isUnit_of_isUnit_map_of_le_jacobson_bot.lean)
-/
@[path]
private lemma main
  {S : Type u} [CommRing S]
  {n : Type v} [Fintype n] [DecidableEq n]
  {𝔫 : Ideal S}
  {A : Matrix n n S}
-- given
  (h₀ : 𝔫 ≤ (⊥ : Ideal S).jacobson)
  (h₁ : IsUnit (A.map (Ideal.Quotient.mk 𝔫))) :
-- imply
  IsUnit A := by
-- proof
  rw [Matrix.isUnit_iff_isUnit_det] at h₁ ⊢
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h₁

  obtain ⟨b, hb⟩ := h₁.exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_one (Ideal.Quotient.mk 𝔫), Ideal.Quotient.eq] at hb
  have hu : IsUnit (A.det * b) := Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (h₀ hb)
  exact isUnit_of_mul_isUnit_left hu


-- created on 2026-10-05
-- updated on 2026-12-31
