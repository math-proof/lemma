import Syntax.Data.List
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
open Complex (I)
open Matrix
open scoped Matrix Real


@[path]
private lemma main
  {n d b : ℕ}
  {P P' Z : ℂ ^ (n × d)}
-- given
  (h₀ : P = [i < n] [j < d]
    if (j : ℕ) % 2 = 0 then
      (((i : ℝ) / (b : ℝ) ^ (((j : ℕ) : ℝ) / d)).sin : ℂ)
    else
      (((i : ℝ) / (b : ℝ) ^ ((((j : ℕ) : ℝ) - 1) / d)).cos : ℂ))
  (h₁ : P' = [i < n] [j < d]
    if (j : ℕ) % 2 = 0 then
      (((i : ℝ) / (b : ℝ) ^ (((j : ℕ) : ℝ) / d)).cos : ℂ)
    else
      (-((i : ℝ) / (b : ℝ) ^ ((((j : ℕ) : ℝ) - 1) / d)).sin : ℂ))
  (h₂ : Z = I • P - P') :
-- imply
  ∀ (i : Fin n) (j : Fin d),
    Z[i, j] = Complex.exp (I * ((π / 2 * (2 - (((j : ℕ) % 2 : ℕ) : ℝ)) - (i : ℝ) / (b : ℝ) ^ (((2 * ((j : ℕ) / 2) : ℕ) : ℝ) / d) : ℝ) : ℂ)) := by
-- proof
  intro i j
  have hP : P i j =
      if (j : ℕ) % 2 = 0 then
        (((i : ℝ) / (b : ℝ) ^ (((j : ℕ) : ℝ) / d)).sin : ℂ)
      else
        (((i : ℝ) / (b : ℝ) ^ ((((j : ℕ) : ℝ) - 1) / d)).cos : ℂ) := by
    simp [h₀]
  have hP' : P' i j =
      if (j : ℕ) % 2 = 0 then
        (((i : ℝ) / (b : ℝ) ^ (((j : ℕ) : ℝ) / d)).cos : ℂ)
      else
        (-((i : ℝ) / (b : ℝ) ^ ((((j : ℕ) : ℝ) - 1) / d)).sin : ℂ) := by
    simp [h₁]
  have hZ : Z i j = I * P i j - P' i j := by
    simp [h₂, Matrix.smul_apply, Matrix.sub_apply]
  have key : ∀ r : ℝ, Complex.exp (I * (r : ℂ)) = (r.cos : ℂ) + (r.sin : ℂ) * I := by
    intro r
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [GetElem.getElem]
  rw [hZ, hP, hP', key]
  obtain hj | hj := Nat.mod_two_eq_zero_or_one (j : ℕ)
  ·
    have e : 2 * ((j : ℕ) / 2) = j := by omega
    have r : π / 2 * (2 - (((j : ℕ) % 2 : ℕ) : ℝ)) - (i : ℝ) / (b : ℝ) ^ (((2 * ((j : ℕ) / 2) : ℕ) : ℝ) / d) =
        π - (i : ℝ) / (b : ℝ) ^ (((j : ℕ) : ℝ) / d) := by
      rw [hj, e]
      push_cast
      ring
    rw [r, Real.cos_pi_sub, Real.sin_pi_sub, ite_eq_left hj, ite_eq_left hj]
    push_cast
    ring
  ·
    have e : 2 * ((j : ℕ) / 2) = (j : ℕ) - 1 := by omega
    have r : π / 2 * (2 - (((j : ℕ) % 2 : ℕ) : ℝ)) - (i : ℝ) / (b : ℝ) ^ (((2 * ((j : ℕ) / 2) : ℕ) : ℝ) / d) =
        π / 2 - (i : ℝ) / (b : ℝ) ^ ((((j : ℕ) : ℝ) - 1) / d) := by
      rw [hj, e, Nat.cast_sub (by omega : 1 ≤ (j : ℕ))]
      push_cast
      ring
    have hj' : ¬(j : ℕ) % 2 = 0 := by omega
    rw [r, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, ite_eq_right hj', ite_eq_right hj']
    push_cast
    ring


-- created on 2020-12-31
-- updated on 2026-12-24
