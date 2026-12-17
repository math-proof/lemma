import Initialize.Tactic.Attr.Basic
import Notation.Algebra.Power


@[path]
private lemma main
  {x a d : ℂ}
-- given
  (h₀ : (x ² + d) ^ (1 / 2 : ℂ) - x = a)
  (h₁ : d ≠ 0) :
-- imply
  x = (d / a - a) / 2 := by
-- proof
  have hs : ((x² + d) ^ (1 / 2 : ℂ))² = x² + d := by
    have := Complex.cpow_ofNat_inv_pow (x² + d) 2
    rw [one_div]
    exact_mod_cast this
  have hx : (x² + d) ^ (1 / 2 : ℂ) = x + a := by rw [← h₀]; ring
  rw [hx] at hs
  have ha : a ≠ 0 := by
    rintro rfl
    apply h₁
    linear_combination -hs
  field_simp
  linear_combination hs


-- created on 2026-09-27
-- updated on 2026-12-16
