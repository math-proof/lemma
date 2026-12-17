import Mathlib
import Notation.Algebra.Power
import Initialize.Tactic.Attr.Basic
open Complex
open scoped Real


private lemma sqrt_sq
  -- given
  (a : ℂ) :
  -- imply
  Complex.sqrt a ^ 2 = a := by
  -- proof
  have h := cpow_nat_inv_pow a two_ne_zero
  rw [Complex.sqrt]
  norm_num at h ⊢
  exact h

private lemma sqrt_re
  -- given
  (a : ℂ) :
  -- imply
  (Complex.sqrt a).re = √((‖a‖ + a.re) / 2) := by
  -- proof
  rw [Complex.sqrt]; exact cpow_inv_two_re a

private lemma abs_sqrt_im
  -- given
  (a : ℂ) :
  -- imply
  |(Complex.sqrt a).im| = √((‖a‖ - a.re) / 2) := by
  -- proof
  rw [Complex.sqrt]; exact abs_cpow_inv_two_im a

private lemma abs_sqrt_im_lt_re {a : ℂ}
  -- given
  (h_a : a.re > 0) :
  -- imply
  |(Complex.sqrt a).im| < (Complex.sqrt a).re := by
  -- proof
  rw [sqrt_re, abs_sqrt_im]
  apply Real.sqrt_lt_sqrt
  ·
    have := re_le_norm a
    linarith
  · linarith

private lemma eq_of_sq_eq_sq_of_re_pos {s t : ℂ}
  -- given
  (h : s² = t²) (h_s : s.re > 0) (h_t : t.re > 0) :
  -- imply
  s = t := by
  -- proof
  obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.1 h
  · exact h
  ·
    exfalso
    rw [h, neg_re] at h_s
    linarith

private lemma sqrt_neg_I_mul_re_pos {x : ℂ}
  -- given
  (h_x : |x.im| < x.re) :
  -- imply
  (Complex.sqrt (-I) * x).re > 0 := by
  -- proof
  rw [Complex.sqrt_neg_I, mul_assoc, re_ofReal_mul]
  have h2 : (0 : ℝ) < √(2⁻¹) := Real.sqrt_pos_of_pos (by norm_num)
  have : ((1 - I) * x).re = x.re + x.im := by simp [mul_re, sub_re, sub_im]
  rw [this]
  exact mul_pos h2 (by cases abs_lt.1 h_x; linarith)

private lemma sqrt_mul_sqrt_eq {u v w : ℂ}
  -- given
  (h_u : u.re > 0) (h_v : v.re > 0) (h_w : w.re > 0)
  (h : u * v = -I * w) :
  -- imply
  Complex.sqrt u * Complex.sqrt v = Complex.sqrt (-I) * Complex.sqrt w := by
  -- proof
  apply eq_of_sq_eq_sq_of_re_pos
  · rw [mul_pow, mul_pow, sqrt_sq, sqrt_sq, sqrt_sq, sqrt_sq, h]
  ·
    have h1 := abs_sqrt_im_lt_re h_u
    have h2 := abs_sqrt_im_lt_re h_v
    rw [mul_re]
    have : |(Complex.sqrt u).im * (Complex.sqrt v).im| < (Complex.sqrt u).re * (Complex.sqrt v).re := by
      rw [abs_mul]
      exact mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)
    have := (abs_lt.1 this).2
    linarith [(abs_lt.1 ‹|(Complex.sqrt u).im * (Complex.sqrt v).im| < _›).1]
  · exact sqrt_neg_I_mul_re_pos (abs_sqrt_im_lt_re h_w)
/--
[Complex_sqrt_mul_sqrt_eq_of_re_pos](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Complex_sqrt_mul_sqrt_eq_of_re_pos.lean)
-/
@[path]
private lemma main
  {u v w : ℂ}
-- given
  (h_u : u.re > 0)
  (h_v : v.re > 0)
  (h_w : w.re > 0)
  (h : u * v = -I * w) :
-- imply
  Complex.sqrt u * Complex.sqrt v = Complex.sqrt (-I) * Complex.sqrt w :=
-- proof
  sqrt_mul_sqrt_eq h_u h_v h_w h


-- created on 2026-10-23
-- updated on 2026-12-17
