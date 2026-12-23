import Syntax.Order.Sup
import Lemma.Real.Eq_0.Lim.of.In_Icc.GtInftySup
import Lemma.Real.PowMul.eq.MulPowS
open Topology Real


@[path]
private lemma main
  {γ : ℝ}
  {x : ℕ → ℝ}
-- given
  (h₀ : γ ∈ Ioo (-1) 0)
  (h₁ : sup[n] |x n| < ∞) :
-- imply
  lim[n → ∞] γ ^ n * x n = 0 := by
-- proof
  let h (n : ℕ) : ℝ := (-1) ^ n * x n
  have h_def : ∀ n, h n * (-1) ^ n = x n := by
    intro n
    have e : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by
      rw [Real.MulPowS.eq.PowMul]
      norm_num
    calc
      _ = (-1) ^ n * (-1) ^ n * x n := by simp only [h]; ring
      _ = x n := by rw [e, one_mul]
  have h₂ : sup[n] |h n| < ∞ := by
    simpa [h, abs_mul] using h₁
  apply (Eq_0.Lim.of.In_Icc.GtInftySup
    (show -γ ∈ Ioo 0 1 from ⟨by linarith [h₀.2], by linarith [h₀.1]⟩) h₂).congr
  intro n
  have e : (-γ) ^ n = (-1) ^ n * γ ^ n := by
    rw [neg_eq_neg_one_mul, PowMul.eq.MulPowS]
  rw [e, ← h_def n]
  ring


-- created on 2023-04-18
-- updated on 2026-12-11
