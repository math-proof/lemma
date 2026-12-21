import Def.Nat.Prop.Int.Int.Int
import Lemma.Int.Gcd.EqAddPowS
open Int


/--
Ported from [FreyPackage.of_counterexample](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_FreyPackage_of_counterexample.lean).
-/
@[path]
private lemma main
  [NeZero (a : ℤ)] [NeZero (b : ℤ)] [NeZero (c : ℤ)]
  {p : ℕ}
-- given
  (h₀ : p.Prime)
  (h₁ : p ≥ 5)
  (H : a ^ p + b ^ p = c ^ p) :
-- imply
  ∃ x y z : ℤ, p.IsFreyTriple x y z := by
-- proof
  have p_odd := h₀.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by decide : 2 < 5) h₁))
  have ⟨a, b, c, a0, b0, c0, ab, H⟩ :
    ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a.gcd b = 1 ∧ a ^ p + b ^ p = c ^ p := by
    obtain ⟨d, a', b', d0, cop, a_eq, b_eq⟩ :=
      Int.exists_gcd_one' (a.gcd_pos_of_ne_zero_left b (NeZero.ne a))
    simp only [a_eq, mul_pow, b_eq] at H
    rw [← add_mul, mul_comm] at H
    have hc := NeZero.ne c
    obtain ⟨c', rfl⟩ := (Int.pow_dvd_pow_iff h₀.ne_zero).1 ⟨_, H.symm⟩
    rw [mul_pow] at H
    exact ⟨a', b', c', left_ne_zero_of_mul (a_eq ▸ NeZero.ne a), left_ne_zero_of_mul (b_eq ▸ NeZero.ne b),
      right_ne_zero_of_mul hc, cop,
      mul_left_cancel₀ (pow_ne_zero _ (mod_cast d0.ne')) H⟩
  have ⟨a, b, c, a0, b0, c0, ab, eb, H⟩ :
    ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a.gcd b = 1 ∧ Even b ∧
      a ^ p + b ^ p = c ^ p := by
    if eb : Even b then
      exact ⟨a, b, c, a0, b0, c0, ab, eb, H⟩
    else if ea : Even a then
      exact ⟨b, a, c, b0, a0, c0, Int.gcd_comm a b ▸ ab, ea, by rwa [add_comm]⟩
    else
      refine ⟨a, -c, -b, a0, neg_ne_zero.2 c0, neg_ne_zero.2 b0, ?_, even_neg.2 ?_, ?_⟩
      ·
        refine Int.gcd_neg.trans (.trans (.symm ?_) ab)
        have : NeZero p := ⟨h₀.ne_zero⟩
        exact Gcd.EqAddPowS H
      ·
        refine ((Int.even_pow (n := p)).1 (H.symm ▸ Int.even_add.2 (iff_of_false ?_ ?_))).1
        · exact fun h => ea (Int.even_pow.1 h).1
        · exact fun h => eb (Int.even_pow.1 h).1
      · simp [p_odd.neg_pow, ← H]
  have ⟨a, b, c, ha0, hb0, hc0, ab, ha3, eb, hFLT⟩ :
    ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a.gcd b = 1 ∧
      a ≡ 3 [ZMOD 4] ∧ Even b ∧ a ^ p + b ^ p = c ^ p := by
    have a_odd' : ∀ {i}, a ≡ i [ZMOD 4] → ¬2 ∣ i := fun ai ei => by
      have ea := (dvd_sub_right ei).1 (.trans (by decide) (Int.modEq_iff_dvd.1 ai))
      simpa +decide [ab] using Int.dvd_gcd ea (even_iff_two_dvd.1 eb)
    mod_cases a_mod : a % 4
    · cases a_odd' a_mod (by decide)
    · exact ⟨-a, -b, -c, neg_ne_zero.2 a0, neg_ne_zero.2 b0, neg_ne_zero.2 c0,
        by rwa [Int.neg_gcd, Int.gcd_neg], a_mod.neg, eb.neg,
        by simp [p_odd.neg_pow, ← H, add_comm]⟩
    · cases a_odd' a_mod (by decide)
    · exact ⟨a, b, c, a0, b0, c0, ab, a_mod, eb, H⟩
  exact ⟨a, b, c, ha0, hb0, hc0, h₀, h₁, hFLT, ab, ha3,
    even_iff_two_dvd.1 eb⟩


-- created on 2026-12-21
