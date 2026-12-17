import Lemma.Complex.PowPowAddDivNeg1'2DivMulISqrt3'2'3.eq.One
import Lemma.Complex.AddPowPowPowPow.eq.Neg
import Lemma.Complex.MulMulPowSSubDivS_2Div13PowAddDivS.eq.DivNeg_3.EqSub_IteEqMul_Ceil_0_IteGtAddArgS_Pi_Neg1.Eq_AddDivMul4Pow_327Pow_2
import Notation.Algebra.Power
open Complex


@[path]
private lemma main
  {x p q δ : ℂ}
  {d : ℤ}
-- given
  (h_δ : δ = 4 * p³ / 27 + q²)
  (h₀ : ⌈3 * arg (-p / 3) / (π * 2) - 1 / 2⌉ - (if p * (⌈(arg (δ ^ (1 / 2 : ℂ) - q) + arg (-δ ^ (1 / 2 : ℂ) - q)) / (2 * π) - 1 / 2⌉ : ℂ) = 0 then 0 else if arg (δ ^ (1 / 2 : ℂ) - q) + arg (-δ ^ (1 / 2 : ℂ) - q) > π then 1 else -1) = d)
  (h₁ : x = (δ ^ (1 / 2 : ℂ) / 2 - q / 2) ^ (1 / 3 : ℂ) * (-1 / 2 + I * √3 / 2) ^ d + (-δ ^ (1 / 2 : ℂ) / 2 - q / 2) ^ (1 / 3 : ℂ)) :
-- imply
  x³ + p * x + q = 0 := by
-- proof
  have hK := MulMulPowSSubDivS_2Div13PowAddDivS.eq.DivNeg_3.EqSub_IteEqMul_Ceil_0_IteGtAddArgS_Pi_Neg1.Eq_AddDivMul4Pow_327Pow_2 h_δ h₀
  have hW3 := PowPowAddDivNeg1'2DivMulISqrt3'2'3.eq.One (d := d)
  have hsum := AddPowPowPowPow.eq.Neg (q := q) (δ := δ)
  rw [h₁]
  linear_combination 3 * ((δ ^ (1 / 2 : ℂ) / 2 - q / 2) ^ (1 / 3 : ℂ) * (-1 / 2 + I * √3 / 2) ^ d + (-δ ^ (1 / 2 : ℂ) / 2 - q / 2) ^ (1 / 3 : ℂ)) * hK + ((δ ^ (1 / 2 : ℂ) / 2 - q / 2) ^ (1 / 3 : ℂ))³ * hW3 + hsum


-- created on 2018-11-20
-- updated on 2026-12-17
