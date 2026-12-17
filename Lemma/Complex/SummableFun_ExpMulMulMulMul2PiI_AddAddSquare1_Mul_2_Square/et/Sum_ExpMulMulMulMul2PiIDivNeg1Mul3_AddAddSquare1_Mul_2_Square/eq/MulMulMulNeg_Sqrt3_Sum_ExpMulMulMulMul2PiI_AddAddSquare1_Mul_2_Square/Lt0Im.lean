import Mathlib
import Initialize.Tactic.Attr.Basic
import Notation.Algebra.Power
open Complex Real
open scoped Topology


noncomputable def hexThetaTerm (σ : ℂ) (p : ℤ × ℤ) : ℂ :=
  cexp (2 * π * I * σ * ((p.1 : ℂ)² + (p.1 : ℂ) * (p.2 : ℂ) + (p.2 : ℂ)²))

noncomputable def hexTheta (σ : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, hexThetaTerm σ p

private lemma hexThetaTerm_swap
-- given
  (σ : ℂ) (x y : ℤ) :
-- imply
  hexThetaTerm σ (x, y) = hexThetaTerm σ (y, x) := by
-- proof
  unfold hexThetaTerm
  congr 1
  push_cast
  ring

private lemma norm_hexThetaTerm
-- given
  (σ : ℂ) (p : ℤ × ℤ) :
-- imply
  ‖hexThetaTerm σ p‖ =
    rexp (-(2 * π * σ.im) * ((p.1 : ℝ)² + (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ)²)) := by
-- proof
  rw [hexThetaTerm, Complex.norm_exp]
  congr 1
  rw [show (2 * (π : ℂ) * I * σ * ((p.1 : ℂ)² + (p.1 : ℂ) * (p.2 : ℂ) + (p.2 : ℂ)²)) =
      (((2 * π * ((p.1 : ℝ)² + (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ)²) : ℝ)) : ℂ) * (σ * I) by push_cast; ring]
  rw [Complex.re_ofReal_mul, Complex.mul_I_re]
  ring

private lemma sq_add_sq_le_two_mul_form
-- given
  (x y : ℝ) :
-- imply
  x² + y² ≤ 2 * (x² + x * y + y²) := by
-- proof
  nlinarith [sq_nonneg (x + y)]

private lemma summable_norm_cexp_neg_quadratic {a : ℂ}
-- given
  (h_a : a.re > 0) (b : ℂ) :
-- imply
  Summable fun n : ℤ => ‖cexp (-π * a * (n : ℂ)² + 2 * π * b * (n : ℂ))‖ := by
-- proof
  rw [summable_norm_iff]
  have hre : (-(π : ℂ) * a).re < 0 := by
    rw [neg_mul, neg_re, Complex.re_ofReal_mul, neg_lt_zero]
    exact mul_pos pi_pos h_a
  have hO : Asymptotics.IsBigO (Filter.cocompact ℝ)
    (fun x : ℝ => cexp (-(π : ℂ) * a * (x : ℂ)² + 2 * π * b * (x : ℂ)))
      (fun x : ℝ => |x| ^ (-2 : ℝ)) :=
    (cexp_neg_quadratic_isLittleO_abs_rpow_cocompact hre (2 * π * b) (-2)).isBigO
  have hZ := hO.comp_tendsto Int.tendsto_coe_cofinite
  simp only [Function.comp_def, Complex.ofReal_intCast] at hZ
  exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) hZ

private lemma summable_rexp_neg_mul_int_sq {c : ℝ}
-- given
  (h_c : c > 0) :
-- imply
  Summable fun n : ℤ => rexp (-(c * (n : ℝ)²)) := by
-- proof
  have h0 : (0 : ℝ) < ((c / π : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    exact div_pos h_c pi_pos
  refine (summable_norm_cexp_neg_quadratic h0 0).congr fun n => ?_
  rw [mul_zero, zero_mul, add_zero, Complex.norm_exp]
  congr 1
  rw [show (-(π : ℂ) * ((c / π : ℝ) : ℂ) * (n : ℂ)²) = ((-(c * (n : ℝ)²) : ℝ) : ℂ) by push_cast; field_simp]
  exact Complex.ofReal_re _

private lemma summable_hexThetaTerm {σ : ℂ}
-- given
  (h_σ : σ.im > 0) :
-- imply
  Summable (hexThetaTerm σ) := by
-- proof
  apply Summable.of_norm
  have hbound : ∀ p : ℤ × ℤ, ‖hexThetaTerm σ p‖ ≤
      rexp (-(π * σ.im * (p.1 : ℝ)²)) * rexp (-(π * σ.im * (p.2 : ℝ)²)) := by
    intro p
    rw [norm_hexThetaTerm, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [sq_add_sq_le_two_mul_form (p.1 : ℝ) (p.2 : ℝ), mul_pos pi_pos h_σ]
  refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) hbound
    (Summable.mul_of_nonneg
      (summable_rexp_neg_mul_int_sq (mul_pos pi_pos h_σ))
      (summable_rexp_neg_mul_int_sq (mul_pos pi_pos h_σ))
      (fun n => (Real.exp_pos _).le) (fun n => (Real.exp_pos _).le))

private lemma ne_zero_of_im_pos {σ : ℂ}
-- given
  (h_σ : σ.im > 0) :
-- imply
  σ ≠ 0 := by
-- proof
  rintro rfl
  simp at h_σ

private lemma re_neg_two_I_mul {σ : ℂ}
-- given
  (h_σ : σ.im > 0) :
-- imply
  (-2 * I * σ).re > 0 := by
-- proof
  rw [show (-2 * I * σ : ℂ) = ((-2 : ℝ) : ℂ) * (σ * I) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.mul_I_re]
  linarith

private lemma re_neg_three_I_mul_div_two {σ : ℂ}
-- given
  (h_σ : σ.im > 0) :
-- imply
  (-3 * I * σ / 2).re > 0 := by
-- proof
  rw [show (-3 * I * σ / 2 : ℂ) = ((-3 / 2 : ℝ) : ℂ) * (σ * I) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.mul_I_re]
  linarith

private lemma im_neg_one_div_three_mul_pos {σ : ℂ}
-- given
  (h_σ : σ.im > 0) :
-- imply
  (-1 / (3 * σ)).im > 0 := by
-- proof
  have h3σ : (3 : ℂ) * σ ≠ 0 := mul_ne_zero (by norm_num) (ne_zero_of_im_pos h_σ)
  have him : ((3 : ℂ) * σ).im = 3 * σ.im := by
    simp [Complex.mul_im]
  rw [show (-1 / (3 * σ) : ℂ) = -((3 : ℂ) * σ)⁻¹ by rw [neg_div, one_div]]
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg, him]
  exact div_pos (by linarith) (Complex.normSq_pos.mpr h3σ)

private lemma neg_pi_div_neg_two_I_mul {σ : ℂ}
-- given
  (h_σ : σ ≠ 0) :
-- imply
  -(π : ℂ) / (-2 * I * σ) = -((π : ℂ) * I) / (2 * σ) := by
-- proof
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) h_σ)
    (mul_ne_zero (by norm_num) h_σ)]
  linear_combination -2 * (π : ℂ) * σ * I_sq

private lemma neg_pi_div_neg_three_I_mul_div_two {σ : ℂ}
-- given
  (h_σ : σ ≠ 0) :
-- imply
  -(π : ℂ) / (-3 * I * σ / 2) = -(2 * (π : ℂ) * I) / (3 * σ) := by
-- proof
  rw [div_eq_div_iff
    (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) h_σ) (by norm_num))
    (mul_ne_zero (by norm_num) h_σ)]
  linear_combination -3 * (π : ℂ) * σ * I_sq

private lemma exponent_initial
-- given
  (σ : ℂ) (x y : ℤ) :
-- imply
  2 * π * I * σ * ((x : ℂ)² + (x : ℂ) * (y : ℂ) + (y : ℂ)²) =
    2 * π * I * σ * (x : ℂ)² + (-π * (-2 * I * σ) * (y : ℂ)² + 2 * π * (I * σ * (x : ℂ)) * (y : ℂ)) := by
-- proof
  ring

private lemma exponent_split {σ : ℂ}
-- given
  (h_σ : σ ≠ 0) (x m : ℤ) :
-- imply
  2 * π * I * σ * (x : ℂ)² + -π / (-2 * I * σ) * ((m : ℂ) + I * (I * σ * (x : ℂ)))² =
    -π * (-3 * I * σ / 2) * (x : ℂ)² + 2 * π * (I * (m : ℂ) / 2) * (x : ℂ) + -π / (-2 * I * σ) * (m : ℂ)² := by
-- proof
  rw [show I * (I * σ * (x : ℂ)) = -σ * (x : ℂ) by linear_combination σ * (x : ℂ) * I_sq, neg_pi_div_neg_two_I_mul h_σ]
  field_simp
  ring

private lemma exponent_total {σ : ℂ}
-- given
  (h_σ : σ ≠ 0) (m k : ℤ) :
-- imply
  -π / (-2 * I * σ) * (m : ℂ)² + -π / (-3 * I * σ / 2) * ((k : ℂ) + I * (I * (m : ℂ) / 2))² =
    2 * π * I * (-1 / (3 * σ)) * ((k : ℂ)² + (k : ℂ) * -(m : ℂ) + (-(m : ℂ))²) := by
-- proof
  rw [show I * (I * (m : ℂ) / 2) = -(m : ℂ) / 2 by linear_combination (m : ℂ) / 2 * I_sq, neg_pi_div_neg_two_I_mul h_σ, neg_pi_div_neg_three_I_mul_div_two h_σ]
  field_simp
  ring

private lemma inner_poisson {σ : ℂ}
-- given
  (h_σ : σ.im > 0) (x : ℤ) :
-- imply
  (∑' y : ℤ, hexThetaTerm σ (x, y)) =
    1 / (-2 * I * σ) ^ (1 / 2 : ℂ) * ∑' m : ℤ,
        (cexp (-π * (-3 * I * σ / 2) * (x : ℂ)² + 2 * π * (I * (m : ℂ) / 2) * (x : ℂ)) * cexp (-π / (-2 * I * σ) * (m : ℂ)²)) := by
-- proof
  have h_a : (-2 * I * σ).re > 0 := re_neg_two_I_mul h_σ
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos h_σ
  calc
    _ = ∑' y : ℤ, cexp (2 * π * I * σ * (x : ℂ)²) * cexp (-π * (-2 * I * σ) * (y : ℂ)² + 2 * π * (I * σ * (x : ℂ)) * (y : ℂ)) := by
      refine tsum_congr fun y => ?_
      rw [hexThetaTerm, ← Complex.exp_add]
      exact congrArg cexp (exponent_initial σ x y)
    _ = cexp (2 * π * I * σ * (x : ℂ)²) * ∑' y : ℤ, cexp (-π * (-2 * I * σ) * (y : ℂ)² + 2 * π * (I * σ * (x : ℂ)) * (y : ℂ)) :=
      tsum_mul_left
    _ = cexp (2 * π * I * σ * (x : ℂ)²) * (1 / (-2 * I * σ) ^ (1 / 2 : ℂ) * ∑' m : ℤ, cexp (-π / (-2 * I * σ) * ((m : ℂ) + I * (I * σ * (x : ℂ)))²)) := by
      rw [Complex.tsum_exp_neg_quadratic h_a (I * σ * (x : ℂ))]
    _ = 1 / (-2 * I * σ) ^ (1 / 2 : ℂ) * ∑' m : ℤ, cexp (2 * π * I * σ * (x : ℂ)²) * cexp (-π / (-2 * I * σ) * ((m : ℂ) + I * (I * σ * (x : ℂ)))²) := by
      rw [tsum_mul_left]
      ring
    _ = 1 / (-2 * I * σ) ^ (1 / 2 : ℂ) * ∑' m : ℤ,
          (cexp (-π * (-3 * I * σ / 2) * (x : ℂ)² + 2 * π * (I * (m : ℂ) / 2) * (x : ℂ)) * cexp (-π / (-2 * I * σ) * (m : ℂ)²)) := by
      congr 1
      refine tsum_congr fun m => ?_
      rw [← Complex.exp_add, ← Complex.exp_add]
      exact congrArg cexp (exponent_split hσ0 x m)

private lemma outer_poisson {σ : ℂ}
-- given
  (h_σ : σ.im > 0) (m : ℤ) :
-- imply
  (∑' x : ℤ,
      (cexp (-π * (-3 * I * σ / 2) * (x : ℂ)² + 2 * π * (I * (m : ℂ) / 2) * (x : ℂ)) * cexp (-π / (-2 * I * σ) * (m : ℂ)²))) =
    1 / (-3 * I * σ / 2) ^ (1 / 2 : ℂ) * ∑' k : ℤ, hexThetaTerm (-1 / (3 * σ)) (k, -m) := by
-- proof
  have h_a : (-3 * I * σ / 2).re > 0 := re_neg_three_I_mul_div_two h_σ
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos h_σ
  calc
    _ = (∑' x : ℤ,
          cexp (-π * (-3 * I * σ / 2) * (x : ℂ)² + 2 * π * (I * (m : ℂ) / 2) * (x : ℂ))) * cexp (-π / (-2 * I * σ) * (m : ℂ)²) :=
      tsum_mul_right
    _ = (1 / (-3 * I * σ / 2) ^ (1 / 2 : ℂ) * ∑' k : ℤ, cexp (-π / (-3 * I * σ / 2) * ((k : ℂ) + I * (I * (m : ℂ) / 2))²)) * cexp (-π / (-2 * I * σ) * (m : ℂ)²) := by
      rw [Complex.tsum_exp_neg_quadratic h_a (I * (m : ℂ) / 2)]
    _ = 1 / (-3 * I * σ / 2) ^ (1 / 2 : ℂ) * ∑' k : ℤ, cexp (-π / (-2 * I * σ) * (m : ℂ)²) * cexp (-π / (-3 * I * σ / 2) * ((k : ℂ) + I * (I * (m : ℂ) / 2))²) := by
      rw [tsum_mul_left]
      ring
    _ = 1 / (-3 * I * σ / 2) ^ (1 / 2 : ℂ) * ∑' k : ℤ, hexThetaTerm (-1 / (3 * σ)) (k, -m) := by
      congr 1
      refine tsum_congr fun k => ?_
      rw [← Complex.exp_add, hexThetaTerm]
      refine congrArg cexp ?_
      push_cast
      exact exponent_total hσ0 m k

private lemma summable_middle {σ : ℂ}
-- given
  (h_σ : σ.im > 0) :
-- imply
  Summable (Function.uncurry fun x m : ℤ =>
    cexp (-π * (-3 * I * σ / 2) * (x : ℂ)² + 2 * π * (I * (m : ℂ) / 2) * (x : ℂ)) * cexp (-π / (-2 * I * σ) * (m : ℂ)²)) := by
-- proof
  have ha₁ : (-3 * I * σ / 2).re > 0 := re_neg_three_I_mul_div_two h_σ
  have ha₂ : ((-2 * I * σ)⁻¹).re > 0 := by
    rw [Complex.inv_re]
    exact div_pos (re_neg_two_I_mul h_σ) (Complex.normSq_pos.mpr
      (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (ne_zero_of_im_pos h_σ)))
  apply Summable.of_norm
  refine Summable.congr
    (Summable.mul_of_nonneg (summable_norm_cexp_neg_quadratic ha₁ 0)
      (summable_norm_cexp_neg_quadratic ha₂ 0)
      (fun x => norm_nonneg _) (fun m => norm_nonneg _)) ?_
  rintro ⟨x, m⟩
  simp only [Function.uncurry_apply_pair, norm_mul]
  congr 1
  ·
    rw [Complex.norm_exp, Complex.norm_exp]
    congr 1
    simp only [Complex.add_re]
    congr 1
    rw [show (2 * (π : ℂ) * (0 : ℂ) * (x : ℂ)) = (0 : ℂ) by ring,
      show (2 * (π : ℂ) * (I * (m : ℂ) / 2) * (x : ℂ)) =
        ((π * (m : ℝ) * (x : ℝ) : ℝ) : ℂ) * I by push_cast; ring]
    rw [Complex.zero_re, Complex.re_ofReal_mul, I_re, mul_zero]
  ·
    refine congrArg norm (congrArg cexp ?_)
    rw [mul_zero, zero_mul, add_zero, div_eq_mul_inv]

private lemma hexTheta_eq_mul_self_neg_inv {σ : ℂ}
-- given
  (h_σ : σ.im > 0) :
-- imply
  hexTheta σ =
    1 / (-2 * I * σ) ^ (1 / 2 : ℂ) * (1 / (-3 * I * σ / 2) ^ (1 / 2 : ℂ)) * hexTheta (-1 / (3 * σ)) := by
-- proof
  have h_σ' : (-1 / (3 * σ)).im > 0 := im_neg_one_div_three_mul_pos h_σ
  calc
    _ = ∑' x : ℤ, ∑' y : ℤ, hexThetaTerm σ (x, y) :=
      (summable_hexThetaTerm h_σ).tsum_prod
    _ = ∑' x : ℤ, (1 / (-2 * I * σ) ^ (1 / 2 : ℂ) * ∑' m : ℤ,
            (cexp (-π * (-3 * I * σ / 2) * (x : ℂ)² + 2 * π * (I * (m : ℂ) / 2) * (x : ℂ)) * cexp (-π / (-2 * I * σ) * (m : ℂ)²))) :=
      tsum_congr fun x => inner_poisson h_σ x
    _ = 1 / (-2 * I * σ) ^ (1 / 2 : ℂ) * ∑' x : ℤ, ∑' m : ℤ,
            (cexp (-π * (-3 * I * σ / 2) * (x : ℂ)² + 2 * π * (I * (m : ℂ) / 2) * (x : ℂ)) * cexp (-π / (-2 * I * σ) * (m : ℂ)²)) :=
      tsum_mul_left
    _ = 1 / (-2 * I * σ) ^ (1 / 2 : ℂ) * ∑' m : ℤ, ∑' x : ℤ,
            (cexp (-π * (-3 * I * σ / 2) * (x : ℂ)² + 2 * π * (I * (m : ℂ) / 2) * (x : ℂ)) * cexp (-π / (-2 * I * σ) * (m : ℂ)²)) := by
      congr 1
      exact ((summable_middle h_σ).tsum_comm).symm
    _ = 1 / (-2 * I * σ) ^ (1 / 2 : ℂ) * ∑' m : ℤ, (1 / (-3 * I * σ / 2) ^ (1 / 2 : ℂ) * ∑' k : ℤ, hexThetaTerm (-1 / (3 * σ)) (k, -m)) := by
      congr 1
      exact tsum_congr fun m => outer_poisson h_σ m
    _ = 1 / (-2 * I * σ) ^ (1 / 2 : ℂ) * (1 / (-3 * I * σ / 2) ^ (1 / 2 : ℂ) * ∑' m : ℤ, ∑' k : ℤ, hexThetaTerm (-1 / (3 * σ)) (k, -m)) := by
      rw [tsum_mul_left]
    _ = 1 / (-2 * I * σ) ^ (1 / 2 : ℂ) * (1 / (-3 * I * σ / 2) ^ (1 / 2 : ℂ)) * hexTheta (-1 / (3 * σ)) := by
      have hS : (∑' m : ℤ, ∑' k : ℤ, hexThetaTerm (-1 / (3 * σ)) (k, -m)) =
          hexTheta (-1 / (3 * σ)) := by
        trans ∑' m : ℤ, ∑' k : ℤ, hexThetaTerm (-1 / (3 * σ)) (-m, k)
        · exact tsum_congr fun m => tsum_congr fun k => hexThetaTerm_swap _ k (-m)
        ·
          trans ∑' m : ℤ, ∑' k : ℤ, hexThetaTerm (-1 / (3 * σ)) (m, k)
          · exact tsum_comp_neg fun m => ∑' k : ℤ, hexThetaTerm (-1 / (3 * σ)) (m, k)
          · exact ((summable_hexThetaTerm h_σ').tsum_prod).symm
      rw [hS]
      ring

private lemma re_cpow_half_mul_cpow_half_pos {a b : ℂ}
-- given
  (h_a : a.re > 0) (h_b : b.re > 0) :
-- imply
  (a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ)).re > 0 := by
-- proof
  have ha0 : a ≠ 0 := fun h => by simp [h] at h_a
  have hb0 : b ≠ 0 := fun h => by simp [h] at h_b
  have harga : |a.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h_a)
  have hargb : |b.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h_b)
  rw [abs_lt] at harga hargb
  have hcos : 0 < Real.cos (a.arg * (1 / 2) + b.arg * (1 / 2)) :=
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [harga.1, hargb.1], by linarith [harga.2, hargb.2]⟩
  rw [Real.cos_add] at hcos
  have hra : 0 < ‖a‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr ha0) _
  have hrb : 0 < ‖b‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hb0) _
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_re,
    Complex.cpow_ofReal_re, Complex.cpow_ofReal_re, Complex.cpow_ofReal_im,
    Complex.cpow_ofReal_im]
  nlinarith [mul_pos hra hrb, hcos]

private lemma eq_of_sq_eq_sq_of_re_pos {a b : ℂ}
-- given
  (h : a² = b²) (h_a : a.re > 0)
  (h_b : b.re > 0) :
-- imply
  a = b := by
-- proof
  cases sq_eq_sq_iff_eq_or_eq_neg.mp h with
  | inl h' => exact h'
  | inr h' =>
    exfalso
    rw [h', Complex.neg_re] at h_a
    linarith

private lemma sq_cpow_half {z : ℂ}
-- given
  (h_z : z ≠ 0) :
-- imply
  (z ^ (1 / 2 : ℂ))² = z := by
-- proof
  rw [sq, ← Complex.cpow_add _ _ h_z]
  norm_num

private lemma cpow_half_mul_cpow_half {σ : ℂ}
-- given
  (h_σ : σ.im > 0) :
-- imply
  (-2 * I * σ) ^ (1 / 2 : ℂ) * (-3 * I * σ / 2) ^ (1 / 2 : ℂ) =
    -I * (√3 : ℂ) * σ := by
-- proof
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos h_σ
  have h_a : (-2 : ℂ) * I * σ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hσ0
  have h_b : (-3 : ℂ) * I * σ / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hσ0) (by norm_num)
  have hs3 : ((√3 : ℝ) : ℂ)² = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  refine eq_of_sq_eq_sq_of_re_pos ?_
    (re_cpow_half_mul_cpow_half_pos (re_neg_two_I_mul h_σ) (re_neg_three_I_mul_div_two h_σ)) ?_
  ·
    rw [mul_pow, sq_cpow_half h_a, sq_cpow_half h_b,
      show (-I * ((√3 : ℝ) : ℂ) * σ)² =
        ((√3 : ℝ) : ℂ)² * (I² * σ²) by ring,
      hs3]
    ring
  ·
    rw [show (-I * ((√3 : ℝ) : ℂ) * σ) = ((√3 : ℝ) : ℂ) * (σ * -I) by ring,
      Complex.re_ofReal_mul, mul_neg, Complex.neg_re, Complex.mul_I_re, neg_neg]
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) h_σ

private lemma cpow_half_ne_zero {z : ℂ}
-- given
  (h_z : z ≠ 0) :
-- imply
  z ^ (1 / 2 : ℂ) ≠ 0 :=
-- proof
  fun h =>
  h_z ((Complex.cpow_eq_zero_iff _ _).mp h).1

private lemma hexTheta_fricke {σ : ℂ}
-- given
  (h_σ : σ.im > 0) :
-- imply
  hexTheta (-1 / (3 * σ)) = -I * (√3 : ℂ) * σ * hexTheta σ := by
-- proof
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos h_σ
  have h_a : (-2 : ℂ) * I * σ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hσ0
  have h_b : (-3 : ℂ) * I * σ / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hσ0) (by norm_num)
  have hu : (-2 * I * σ) ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero h_a
  have hv : (-3 * I * σ / 2) ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero h_b
  have hone : (-2 * I * σ) ^ (1 / 2 : ℂ) * (-3 * I * σ / 2) ^ (1 / 2 : ℂ) * (1 / (-2 * I * σ) ^ (1 / 2 : ℂ) * (1 / (-3 * I * σ / 2) ^ (1 / 2 : ℂ))) = 1 := by
    field_simp
  rw [hexTheta_eq_mul_self_neg_inv h_σ, ← cpow_half_mul_cpow_half h_σ, ← mul_assoc, hone,
    one_mul]
/--
[HexagonalLattice_summable_thetaTerm_and_tsum_neg_inv_three_mul](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_HexagonalLattice_summable_thetaTerm_and_tsum_neg_inv_three_mul.lean)
-/
@[path]
private lemma main
  {σ : ℂ}
-- given
  (h_σ : σ.im > 0) :
-- imply
  Summable (fun p : ℤ × ℤ =>
      Complex.exp (2 * (Real.pi : ℂ) * I * σ * ((p.1 : ℂ)² + (p.1 : ℂ) * (p.2 : ℂ) + (p.2 : ℂ)²))) ∧
    (∑' p : ℤ × ℤ, Complex.exp (2 * (Real.pi : ℂ) * I * (-1 / (3 * σ)) * ((p.1 : ℂ)² + (p.1 : ℂ) * (p.2 : ℂ) + (p.2 : ℂ)²))) =
      -I * (√3 : ℂ) * σ * ∑' p : ℤ × ℤ, Complex.exp (2 * (Real.pi : ℂ) * I * σ * ((p.1 : ℂ)² + (p.1 : ℂ) * (p.2 : ℂ) + (p.2 : ℂ)²)) :=
-- proof
  ⟨summable_hexThetaTerm h_σ, hexTheta_fricke h_σ⟩


-- created on 2026-10-23
-- updated on 2026-12-17
