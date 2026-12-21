import Lemma.Int.Gcd.EqAddPowS
import Mathlib.NumberTheory.FLT.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
open Int


/--
Adapted from [FreyPackage](https://github.com/anthropics/fermats-last-theorem/blob/main/Definitions/Def_FLTPrelim_FreyPackage.lean).
Copyright (c) 2024 Kevin Buzzard, Ruben Van de Velde, Pietro Monticone.
Released under the Apache License 2.0.
-/
private def IsFreyTriple (a b c : ℤ) (p : ℕ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ p.Prime ∧ 5 ≤ p ∧ a ^ p + b ^ p = c ^ p ∧
    a.gcd b = 1 ∧ (a : ZMod 4) = 3 ∧ (b : ZMod 2) = 0

private def freyCurve (a b : ℤ) (p : ℕ) : WeierstrassCurve ℚ where
  a₁ := 1
  a₂ := (b ^ p - 1 - a ^ p) / 4
  a₃ := 0
  a₄ := -a ^ p * b ^ p / 16
  a₆ := 0

/--
Ported from [FreyPackage.of_counterexample](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_FreyPackage_of_counterexample.lean).
-/
private lemma ofCounterexample
  {a b c : ℤ} {p : ℕ}
-- given
  (h₀ : p.Prime)
  (h₁ : p ≥ 5)
  (h₂ : a ≠ 0)
  (h₃ : b ≠ 0)
  (h₄ : c ≠ 0)
  (H : a ^ p + b ^ p = c ^ p) :
-- imply
  ∃ x y z : ℤ, IsFreyTriple x y z p := by
-- proof
  have p_odd := h₀.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by decide : 2 < 5) h₁))
  have ⟨a, b, c, a0, b0, c0, ab, H⟩ :
    ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a.gcd b = 1 ∧ a ^ p + b ^ p = c ^ p := by
    obtain ⟨d, a', b', d0, cop, a_eq, b_eq⟩ :=
      Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left b h₂)
    simp only [a_eq, mul_pow, b_eq] at H
    rw [← add_mul, mul_comm] at H
    obtain ⟨c', rfl⟩ := (Int.pow_dvd_pow_iff h₀.ne_zero).1 ⟨_, H.symm⟩
    rw [mul_pow] at H
    exact ⟨a', b', c', left_ne_zero_of_mul (a_eq ▸ h₂), left_ne_zero_of_mul (b_eq ▸ h₃),
      right_ne_zero_of_mul h₄, cop,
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
  exact ⟨a, b, c, ha0, hb0, hc0, h₀, h₁, hFLT, ab,
    (ZMod.intCast_eq_intCast_iff ..).2 ha3,
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 (even_iff_two_dvd.1 eb)⟩

/--
Ported from [FreyPackage.freyCurve_discriminant](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_FreyPackage_freyCurve_discriminant.lean).
-/
private lemma freyDiscriminant
  {a b c : ℤ} {p : ℕ}
-- given
  (H : a ^ p + b ^ p = c ^ p) :
-- imply
  (freyCurve a b p).Δ = (a * b * c) ^ (2 * p) / 2 ^ 8 := by
-- proof
  have h : (c : ℚ) ^ p = (a : ℚ) ^ p + (b : ℚ) ^ p := by
    exact_mod_cast H.symm
  rw [mul_comm 2 p, pow_mul, mul_pow, mul_pow, h]
  simp only [freyCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/--
Pending proof of [FreyPackage.no_frey_package](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_FreyPackage_no_frey_package.lean).
-/
private lemma noFreyPackage
  {a b c : ℤ} {p : ℕ}
-- given
  (E : (freyCurve a b p).IsElliptic) :
-- imply
  ¬ IsFreyTriple a b c p := by
-- proof
  sorry

/--
Partial port of [FreyPackage.fermatLastTheoremFor_of_five_le](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_FreyPackage_fermatLastTheoremFor_of_five_le.lean).
The normalized triple gives an elliptic Frey curve. The contradiction in
`noFreyPackage` remains unproved.
-/
@[path]
private lemma main
  [NeZero (a : ℕ)] [NeZero (b : ℕ)] [NeZero (c : ℕ)]
  {p : ℕ}
-- given
  (h₀ : p.Prime)
  (h₁ : p ≥ 5) :
-- imply
  a ^ p + b ^ p ≠ c ^ p := by
-- proof
  refine (fermatLastTheoremFor_iff_int (n := p)).mpr ?_ a b c (NeZero.ne a) (NeZero.ne b) (NeZero.ne c)
  intro a b c ha hb hc H
  obtain ⟨x, y, z, h⟩ := ofCounterexample h₀ h₁ ha hb hc H
  refine noFreyPackage ?_ h
  obtain ⟨hx, hy, hz, _, _, heq, _⟩ := h
  constructor
  rw [freyDiscriminant heq, isUnit_iff_ne_zero]
  exact div_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by exact_mod_cast hx)
    (by exact_mod_cast hy)) (by exact_mod_cast hz))) (by norm_num)


-- created on 2026-12-21
