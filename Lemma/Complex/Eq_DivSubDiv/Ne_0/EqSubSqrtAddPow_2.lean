import Mathlib.Analysis.RCLike.Sqrt
import Initialize.Tactic.Attr.Basic
import Notation.Algebra.Power


@[path]
private lemma main
  {x a d : ℂ}
-- given
  (h : Complex.sqrt (x² + d) - x = a)
  (h_d : d ≠ 0) :
-- imply
  x = (d / a - a) / 2 := by
-- proof
  have hsqr : Complex.sqrt (x² + d) = x + a := calc
    _ = Complex.sqrt (x² + d) - x + x := by ring
    _ = a + x := by rw [h]
    _ = x + a := by ring
  have hsq : (Complex.sqrt (x² + d))² = x² + d := by
    if hz : x² + d = 0 then
      rw [hz, Complex.sqrt_zero, zero_pow (by norm_num)]
    else
      rw [sqrt_eq_exp hz, pow_two]
      rw [← Complex.exp_add, ← two_mul]
      have hlog : 2 * (Complex.log (x² + d) / 2) = Complex.log (x² + d) := by ring
      rw [hlog]
      exact Complex.exp_log hz
  have heq : x² + d = (x + a)² := by
    have hsq2 := congr_arg (fun y : ℂ => y²) hsqr
    rwa [hsq] at hsq2
  have h1 : d = 2 * x * a + a² := calc
    _ = x² + d - x² := by ring
    _ = (x + a)² - x² := by rw [heq]
    _ = 2 * x * a + a² := by ring
  have ha : a ≠ 0 := by
    by_contra ha0
    have : d = 0 := by
      rw [ha0] at h1
      ring_nf at h1 ⊢
      exact h1
    exact h_d this
  have h2 : 2 * a * x = d - a² := calc
    _ = 2 * x * a := by ring
    _ = d - a² := by rw [h1]; ring
  calc
    _ = (d - a²) / (2 * a) := by
      rw [eq_div_iff (show (2 * a : ℂ) ≠ 0 from mul_ne_zero (by norm_num) ha)]
      ring_nf at h2 ⊢
      exact h2
    _ = (d / a - a) / 2 := by field_simp [ha]


-- created on 2021-11-09
-- updated on 2026-12-16
