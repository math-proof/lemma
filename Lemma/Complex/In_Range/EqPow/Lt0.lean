import Mathlib
import Initialize.Tactic.Attr.Basic


/--
[RingHom_mem_range_of_pow_eq_one](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_RingHom_mem_range_of_pow_eq_one.lean)
-/
@[path]
private lemma main
  [Field F] [IsAlgClosed F] [CharZero F]
  {σ : F →+* ℂ}
  {ζ : ℂ}
  {n : ℕ}
-- given
  (h_n : n > 0)
  (h_ζ : ζ ^ n = 1) :
-- imply
  ζ ∈ σ.range := by
-- proof
  have : NeZero n := ⟨h_n.ne'⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.prim (M := F) (n := n)
  obtain ⟨i, -, hi⟩ := (hζ₀.map_of_injective σ.injective).eq_pow_of_pow_eq_one h_ζ
  exact ⟨ζ₀ ^ i, by rw [map_pow, hi]⟩


-- created on 2026-10-03
-- updated on 2026-12-17
