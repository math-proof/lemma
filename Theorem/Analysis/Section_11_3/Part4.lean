module
public import Mathlib
public import Theorem.Analysis.Section_9_6
public import Theorem.Analysis.Section_11_2.Part6
public import Theorem.Analysis.Section_11_3.Part3
public import Abbrev.Chapter11.Prop.BoundedInterval.FunctionRealS


public section

/-!
# Analysis I, Section 11.3: Upper and lower Riemann integrals

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- The upper and lower Riemann integral; the Riemann integral.
- Upper and lower Riemann sums.

-/
namespace Chapter11

open BoundedInterval Chapter9

/-- Remark 11.3.8 -/
theorem integ_on_subsingleton {f:ℝ → ℝ} {I: BoundedInterval} (hI: I.length = 0) :
  IntegrableOn f I ∧ integ f I = 0 := by
  have hb : BddOn f I := by
    by_cases h : (I : Set ℝ).Nonempty
    · obtain ⟨x, hx⟩ := h
      refine ⟨|f x|, fun y hy => ?_⟩
      have he := BoundedInterval.dist_le_length hy hx
      rw [hI, abs_nonpos_iff, sub_eq_zero] at he
      exact he ▸ le_rfl
    · exact ⟨0, fun x hx => (h ⟨x, hx⟩).elim⟩
  have hl := le_lower_integral hb.choose_spec
  have hu := upper_integral_le hb.choose_spec
  rw [hI, mul_zero] at hl hu
  have hle := lower_integral_le_upper hb
  exact ⟨⟨hb, hle.antisymm (hu.trans hl)⟩, hu.antisymm (hl.trans hle)⟩

end Chapter11
