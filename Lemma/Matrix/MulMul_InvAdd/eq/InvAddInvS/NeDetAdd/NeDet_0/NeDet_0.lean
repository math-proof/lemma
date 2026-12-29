import Initialize.Tactic.Attr.Basic
import Syntax.Term.Pow_Prod


@[path]
private lemma main
  {n : ℕ}
  {A B : ℝ ^ (n × n)}
-- given
  (h₀ : A.det ≠ 0)
  (h₁ : B.det ≠ 0)
  (h₂ : (A + B).det ≠ 0) :
-- imply
  A * (A + B)⁻¹ * B = (A⁻¹ + B⁻¹)⁻¹ := by
-- proof
  have e1 : B * B⁻¹ = 1 := B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr h₁)
  have e2 : A * A⁻¹ = 1 := A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr h₀)
  have e3 : (A + B)⁻¹ * (A + B) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h₂)
  symm
  apply Matrix.inv_eq_left_inv
  calc
    _ = A * ((A + B)⁻¹ * (A + B)) * A⁻¹ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, e1, e2, Matrix.mul_one]
      abel
    _ = 1 := by rw [e3, Matrix.mul_one, e2]


-- created on 2023-05-01
-- updated on 2026-12-28
