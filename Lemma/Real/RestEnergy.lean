module
public import Notation.Algebra.Power
public import Initialize.Tactic.Attr.Basic


/--
At zero momentum, nonnegative energy selects the nonnegative root of the
[energy–momentum relation](?lemma=Real.EnergyMomentum).
-/
@[path]
private lemma main
  {E₀ m p c : ℝ}
-- given
  (h₀ : E₀² = m² * c⁴ + p² * c²)
  (h₁ : p = 0)
  (h₂ : E₀ ≥ 0)
  (h₃ : m ≥ 0) :
-- imply
  E₀ = m * c² := by
-- proof
  apply (sq_eq_sq₀ h₂ (mul_nonneg h₃ (sq_nonneg c))).mp
  rw [h₀, h₁, mul_pow, ← pow_mul]
  simp


-- created on 2026-12-23
