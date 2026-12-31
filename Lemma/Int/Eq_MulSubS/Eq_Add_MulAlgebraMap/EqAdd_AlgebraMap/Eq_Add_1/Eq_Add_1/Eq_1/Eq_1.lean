import Initialize.Tactic.Attr.Basic


/--
[IharaTower_RungAssembly_map_delta_of_sq_sub](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_IharaTower_RungAssembly_map_delta_of_sq_sub.lean)
-/
@[path]
private lemma main
  [CommRing 𝒪] [CommRing T] [Algebra 𝒪 T]
  {h₀ : T →ₐ[𝒪] 𝒪}
  {a t Δ : T}
  {p h₁ h₂ h₃ h₄ : ℕ}
-- given
  (h₅ : h₁ = 1)
  (h₆ : h₂ = 1)
  (h₇ : h₃ = p + 1)
  (h₈ : h₄ = p + 1)
  (h₉ : a * a - t * a + algebraMap 𝒪 T (p : 𝒪) = 0)
  (u : Δ = a ^ 2 * (algebraMap 𝒪 T (h₁ : 𝒪) * t) - a * (algebraMap 𝒪 T (h₃ : 𝒪) + algebraMap 𝒪 T (h₄ : 𝒪)) + algebraMap 𝒪 T (h₂ : 𝒪) * t) :
-- imply
  h₀ Δ = (h₀ a - h₀ (t - a)) * (h₀ a ^ 2 - 1) := by
-- proof
  subst h₅ h₆ h₇ h₈ u
  have hab : h₀ a * h₀ (t - a) = p := by
    have h := congrArg h₀ h₉
    simp only [map_add, map_sub, map_mul, map_natCast, map_zero] at h
    rw [map_sub]
    linear_combination -h
  simp only [map_sub, map_mul, map_add, map_pow, map_natCast, Nat.cast_one, Nat.cast_add, map_one] at hab ⊢
  linear_combination 2 * h₀ a * hab


-- created on 2026-10-05
-- updated on 2027-01-01
