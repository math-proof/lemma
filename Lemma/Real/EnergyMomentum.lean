module
public import Notation.Algebra.Power
public import Initialize.Tactic.Attr.Basic


/--
The energy–momentum relation for a massive particle follows from the Lorentz
factor identity and the relativistic formulas for energy and momentum magnitude.
-/
@[path]
private lemma main
  {E m p c v γ : ℝ}
-- given
  (h₀ : γ² * (c² - v²) = c²)
  (h₁ : E = γ * m * c²)
  (h₂ : p = γ * m * v) :
-- imply
  E² = m² * c⁴ + p² * c² := by
-- proof
  rw [h₁, h₂]
  linear_combination m² * c² * h₀


-- created on 2026-12-23
