import Lemma.Complex.PowPowAddDivNeg1'2DivMulISqrt3'2'3.eq.One
import Lemma.Complex.PowAddDivNeg1'2DivMulISqrt3'2.eq.PowAddDivNeg1'2DivMulISqrt3'2EMod3
import Lemma.Complex.AddPowPowPowPow.eq.Neg
import Lemma.Complex.MulMulPowSSubDivS_2Div13PowAddDivS.eq.DivNeg_3.EqSub_IteEqMul_Ceil_0_IteGtAddArgS_Pi_Neg1.Eq_AddDivMul4Pow_327Pow_2
import Notation.Algebra.Power
open Complex
open Complex (I)


@[path]
private lemma main
  {x α β γ p q δ' δ y y₀ y₁ : ℂ}
  {d : ℤ}
-- given
  (h_p : p = -γ - (-α / 2)² / 3)
  (h_q : q = (-α / 2)³ / 27 * 2 + (-β² / 8 + α * γ / 2) - (-α / 2) * -γ / 3)
  (h_δ' : δ' = 4 * p³ / 27 + q²)
  (h₀ : ⌈3 * arg (-p / 3) / (π * 2) - 1 / 2⌉ - (if p * (⌈(arg (δ' ^ (1 / 2 : ℂ) - q) + arg (-δ' ^ (1 / 2 : ℂ) - q)) / (2 * π) - 1 / 2⌉ : ℂ) = 0 then 0 else if arg (δ' ^ (1 / 2 : ℂ) - q) + arg (-δ' ^ (1 / 2 : ℂ) - q) > π then 1 else -1) = d)
  (h_δ : δ = -(α² / 3 + 4 * γ)³ / 27 + (-α³ / 27 + 4 * α * γ / 3 - β² / 2)²)
  (h_y : y = (α³ / 27 - 4 * α * γ / 3 + β² / 2 + δ ^ (1 / 2 : ℂ)) ^ (1 / 3 : ℂ) * (-1 / 2 + I * √3 / 2) ^ d + (α³ / 27 - 4 * α * γ / 3 + β² / 2 - δ ^ (1 / 2 : ℂ)) ^ (1 / 3 : ℂ))
  (h_y₀ : y₀ = -2 * α / 3 + y)
  (h_y₁ : y₁ = 4 * α / 3 + y)
  (h : x⁴ + α * x² + β * x + γ = 0)
  (h_β : β ≠ 0) :
-- imply
  x = (2 * β / y₀ ^ (1 / 2 : ℂ) - y₁) ^ (1 / 2 : ℂ) / 2 - y₀ ^ (1 / 2 : ℂ) / 2 ∨
  x = -(2 * β / y₀ ^ (1 / 2 : ℂ) - y₁) ^ (1 / 2 : ℂ) / 2 - y₀ ^ (1 / 2 : ℂ) / 2 ∨
  x = (-2 * β / y₀ ^ (1 / 2 : ℂ) - y₁) ^ (1 / 2 : ℂ) / 2 + y₀ ^ (1 / 2 : ℂ) / 2 ∨
  x = -(-2 * β / y₀ ^ (1 / 2 : ℂ) - y₁) ^ (1 / 2 : ℂ) / 2 + y₀ ^ (1 / 2 : ℂ) / 2 := by
-- proof
  have scale : ∀ (c : ℝ) (z e : ℂ), 0 < c → ((c : ℂ) * z) ^ e = (c : ℂ) ^ e * z ^ e := by
    intro c z e hc
    if hz : z = 0 then
      subst hz
      if he : e = 0 then
        subst he
        simp
      else
        simp [Complex.zero_cpow he]
    else
      have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc' hz), Complex.cpow_def_of_ne_zero hc', Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add, Complex.log_ofReal_mul hc hz, Complex.ofReal_log hc.le]
      ring_nf
  have c16 : ((16 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 4 := by
    rw [show ((16 : ℝ) : ℂ) = (4 : ℂ)² by norm_num, one_div]
    exact_mod_cast Complex.pow_cpow_nat_inv (x := 4) (n := 2) (by norm_num) (by simp; positivity) (by simp; positivity)
  have c8 : ((8 : ℝ) : ℂ) ^ (1 / 3 : ℂ) = 2 := by
    rw [show ((8 : ℝ) : ℂ) = (2 : ℂ)³ by norm_num, one_div]
    exact_mod_cast Complex.pow_cpow_nat_inv (x := 2) (n := 3) (by norm_num) (by simp; positivity) (by simp; positivity)
  have hs' : δ ^ (1 / 2 : ℂ) = 4 * δ' ^ (1 / 2 : ℂ) := by
    have e : δ = ((16 : ℝ) : ℂ) * δ' := by rw [h_δ, h_δ', h_p, h_q]; push_cast; ring
    rw [e, scale 16 δ' _ (by norm_num), c16]
  have hA : (α³ / 27 - 4 * α * γ / 3 + β² / 2 + δ ^ (1 / 2 : ℂ)) ^ (1 / 3 : ℂ) = 2 * (δ' ^ (1 / 2 : ℂ) / 2 - q / 2) ^ (1 / 3 : ℂ) := by
    have e : α³ / 27 - 4 * α * γ / 3 + β² / 2 + δ ^ (1 / 2 : ℂ) = ((8 : ℝ) : ℂ) * (δ' ^ (1 / 2 : ℂ) / 2 - q / 2) := by
      rw [hs', h_q]; push_cast; ring
    rw [e, scale 8 _ _ (by norm_num), c8]
  have hB : (α³ / 27 - 4 * α * γ / 3 + β² / 2 - δ ^ (1 / 2 : ℂ)) ^ (1 / 3 : ℂ) = 2 * (-δ' ^ (1 / 2 : ℂ) / 2 - q / 2) ^ (1 / 3 : ℂ) := by
    have e : α³ / 27 - 4 * α * γ / 3 + β² / 2 - δ ^ (1 / 2 : ℂ) = ((8 : ℝ) : ℂ) * (-δ' ^ (1 / 2 : ℂ) / 2 - q / 2) := by
      rw [hs', h_q]; push_cast; ring
    rw [e, scale 8 _ _ (by norm_num), c8]
  have hK := MulMulPowSSubDivS_2Div13PowAddDivS.eq.DivNeg_3.EqSub_IteEqMul_Ceil_0_IteGtAddArgS_Pi_Neg1.Eq_AddDivMul4Pow_327Pow_2 h_δ' h₀
  have hW3 := PowPowAddDivNeg1'2DivMulISqrt3'2'3.eq.One (d := d)
  have hsum := AddPowPowPowPow.eq.Neg (q := q) (δ := δ')
  rw [hA, hB] at h_y
  generalize (δ' ^ (1 / 2 : ℂ) / 2 - q / 2) ^ (1 / 3 : ℂ) = A' at hK hsum h_y
  generalize (-δ' ^ (1 / 2 : ℂ) / 2 - q / 2) ^ (1 / 3 : ℂ) = B' at hK hsum h_y
  generalize (-1 / 2 + I * √3 / 2 : ℂ) ^ d = W at hK hW3 h_y
  have hres : (y / 2)³ + p * (y / 2) + q = 0 := by
    rw [h_y]
    linear_combination 3 * (A' * W + B') * hK + A'³ * hW3 + hsum
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r = (y + α / 3) / 2 := ⟨_, rfl⟩
  have hβ2 : β² = y₀ * (4 * r² - 4 * γ) := by
    rw [h_y₀, hr]
    rw [h_p, h_q] at hres
    linear_combination (-8 : ℂ) * hres
  have hy0 : y₀ ≠ 0 := by
    intro h0
    apply h_β
    have : β² = 0 := by rw [hβ2, h0]; ring
    exact (pow_eq_zero_iff (by norm_num)).mp this
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = y₀ ^ (1 / 2 : ℂ) := ⟨_, rfl⟩
  have hs2 : s² = y₀ := by rw [hs]; exact SquarePow_Div1'2.eq.Self y₀
  have hsne : s ≠ 0 := by
    intro h0
    apply hy0
    rw [← hs2, h0]
    ring
  rw [← hs]
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = β / s := ⟨_, rfl⟩
  have hb : β = u * s := by rw [hu]; field_simp
  have e1 : 2 * β / s = 2 * u := by rw [hu]; ring
  have e2 : -2 * β / s = -2 * u := by rw [hu]; ring
  rw [e1, e2]
  obtain ⟨t0, ht0d⟩ : ∃ t : ℂ, t = (2 * u - y₁) ^ (1 / 2 : ℂ) := ⟨_, rfl⟩
  obtain ⟨t1, ht1d⟩ : ∃ t : ℂ, t = (-2 * u - y₁) ^ (1 / 2 : ℂ) := ⟨_, rfl⟩
  rw [← ht0d, ← ht1d]
  have ha : α = 2 * r - s² := by rw [hs2, h_y₀, hr]; ring
  have hy1 : y₁ = 4 * r - s² := by rw [hs2, h_y₁, h_y₀, hr]; ring
  have ht0 : t0² = 2 * u - 4 * r + s² := by rw [ht0d, SquarePow_Div1'2.eq.Self, hy1]; ring
  have ht1 : t1² = -2 * u - 4 * r + s² := by rw [ht1d, SquarePow_Div1'2.eq.Self, hy1]; ring
  have hg : γ = r² - u² / 4 := by
    have e : y₀ * (u² - (4 * r² - 4 * γ)) = 0 := by
      linear_combination hβ2 - (β + u * s) * hb - u² * hs2
    obtain h0 | h0 := mul_eq_zero.mp e
    · exact absurd h0 hy0
    · linear_combination h0 / 4
  have fac : (x - (t0 / 2 - s / 2)) * (x - (-t0 / 2 - s / 2)) * ((x - (t1 / 2 + s / 2)) * (x - (-t1 / 2 + s / 2))) = 0 := by
    rw [← h]
    linear_combination -x² * ha + -x * hb + (-1 : ℂ) * hg + -(-s - t1 + 2 * x) * (-s + t1 + 2 * x) / 16 * ht0 + -(2 * r + 2 * s * x - u + 2 * x²) / 8 * ht1
  obtain h12 | h34 := mul_eq_zero.mp fac
  ·
    obtain h1 | h2 := mul_eq_zero.mp h12
    ·
      left
      linear_combination h1
    ·
      right
      left
      linear_combination h2
  ·
    obtain h3 | h4 := mul_eq_zero.mp h34
    ·
      right
      right
      left
      linear_combination h3
    ·
      right
      right
      right
      linear_combination h4

@[path]
private lemma mod_3
  {x α β γ p q δ' δ y y₀ y₁ : ℂ}
  {d : ℤ}
-- given
  (h_p : p = -γ - (-α / 2)² / 3)
  (h_q : q = (-α / 2)³ / 27 * 2 + (-β² / 8 + α * γ / 2) - (-α / 2) * -γ / 3)
  (h_δ' : δ' = 4 * p³ / 27 + q²)
  (h₀ : (⌈3 * arg (-p / 3) / (π * 2) - 1 / 2⌉ - (if p * (⌈(arg (δ' ^ (1 / 2 : ℂ) - q) + arg (-δ' ^ (1 / 2 : ℂ) - q)) / (2 * π) - 1 / 2⌉ : ℂ) = 0 then 0 else if arg (δ' ^ (1 / 2 : ℂ) - q) + arg (-δ' ^ (1 / 2 : ℂ) - q) > π then 1 else -1)) % 3 = d)
  (h_δ : δ = -(α² / 3 + 4 * γ)³ / 27 + (-α³ / 27 + 4 * α * γ / 3 - β² / 2)²)
  (h_y : y = (α³ / 27 - 4 * α * γ / 3 + β² / 2 + δ ^ (1 / 2 : ℂ)) ^ (1 / 3 : ℂ) * (-1 / 2 + I * √3 / 2) ^ d + (α³ / 27 - 4 * α * γ / 3 + β² / 2 - δ ^ (1 / 2 : ℂ)) ^ (1 / 3 : ℂ))
  (h_y₀ : y₀ = -2 * α / 3 + y)
  (h_y₁ : y₁ = 4 * α / 3 + y)
  (h : x⁴ + α * x² + β * x + γ = 0)
  (h_β : β ≠ 0) :
-- imply
  x = (2 * β / y₀ ^ (1 / 2 : ℂ) - y₁) ^ (1 / 2 : ℂ) / 2 - y₀ ^ (1 / 2 : ℂ) / 2 ∨
  x = -(2 * β / y₀ ^ (1 / 2 : ℂ) - y₁) ^ (1 / 2 : ℂ) / 2 - y₀ ^ (1 / 2 : ℂ) / 2 ∨
  x = (-2 * β / y₀ ^ (1 / 2 : ℂ) - y₁) ^ (1 / 2 : ℂ) / 2 + y₀ ^ (1 / 2 : ℂ) / 2 ∨
  x = -(-2 * β / y₀ ^ (1 / 2 : ℂ) - y₁) ^ (1 / 2 : ℂ) / 2 + y₀ ^ (1 / 2 : ℂ) / 2 := by
-- proof
  obtain ⟨D, hD⟩ : ∃ D : ℤ, ⌈3 * arg (-p / 3) / (π * 2) - 1 / 2⌉ - (if p * (⌈(arg (δ' ^ (1 / 2 : ℂ) - q) + arg (-δ' ^ (1 / 2 : ℂ) - q)) / (2 * π) - 1 / 2⌉ : ℂ) = 0 then 0 else if arg (δ' ^ (1 / 2 : ℂ) - q) + arg (-δ' ^ (1 / 2 : ℂ) - q) > π then 1 else -1) = D := ⟨_, rfl⟩
  rw [hD] at h₀
  exact main h_p h_q h_δ' hD h_δ (by rw [h_y, ← h₀, ← PowAddDivNeg1'2DivMulISqrt3'2.eq.PowAddDivNeg1'2DivMulISqrt3'2EMod3]) h_y₀ h_y₁ h h_β


-- created on 2018-11-27
-- updated on 2026-12-17
