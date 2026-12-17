import Lemma.Complex.EqAddAddPow_3Mul.Eq_Add_PowSubDivS_2Div13.EqSub_IteEqMul_Ceil_0_IteGtAddArgS_Pi_Neg1.Eq_AddDivMul4Pow_327Pow_2
open Complex


@[path]
private lemma main
  {x a b c p q δ : ℂ}
  {d : ℤ}
-- given
  (h_p : p = b - a² / 3)
  (h_q : q = a³ / 27 * 2 + c - a * b / 3)
  (h_δ : δ = 4 * p³ / 27 + q²)
  (h₀ : ⌈3 * arg (-p / 3) / (π * 2) - 1 / 2⌉ - (if p * (⌈(arg (δ ^ (1 / 2 : ℂ) - q) + arg (-δ ^ (1 / 2 : ℂ) - q)) / (2 * π) - 1 / 2⌉ : ℂ) = 0 then 0 else if arg (δ ^ (1 / 2 : ℂ) - q) + arg (-δ ^ (1 / 2 : ℂ) - q) > π then 1 else -1) = d)
  (h₁ : x = (δ ^ (1 / 2 : ℂ) / 2 - q / 2) ^ (1 / 3 : ℂ) * (-1 / 2 + I * √3 / 2) ^ d + (-δ ^ (1 / 2 : ℂ) / 2 - q / 2) ^ (1 / 3 : ℂ) - a / 3) :
-- imply
  x³ + a * x² + b * x + c = 0 := by
-- proof
  have h := EqAddAddPow_3Mul.Eq_Add_PowSubDivS_2Div13.EqSub_IteEqMul_Ceil_0_IteGtAddArgS_Pi_Neg1.Eq_AddDivMul4Pow_327Pow_2 (x := x + a / 3) h_δ h₀ (by rw [h₁]; ring)
  subst h_p h_q
  linear_combination h


-- created on 2018-11-20
-- updated on 2026-12-17
