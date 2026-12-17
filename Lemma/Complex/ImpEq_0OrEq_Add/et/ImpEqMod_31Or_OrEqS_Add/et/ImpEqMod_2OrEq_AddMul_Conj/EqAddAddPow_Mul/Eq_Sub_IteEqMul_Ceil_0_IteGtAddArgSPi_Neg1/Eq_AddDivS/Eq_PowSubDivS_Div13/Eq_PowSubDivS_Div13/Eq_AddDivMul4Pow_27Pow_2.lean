import Lemma.Complex.AddAddSquareAddDivNeg1'2DivMulISqrt3'2AddDivNeg1'2DivMulISqrt3'2'1.eq.Zero
import Lemma.Complex.ConjAddDivNeg1'2DivMulISqrt3'2.eq.SquareAddDivNeg1'2DivMulISqrt3'2
import Lemma.Complex.PowPowAddDivNeg1'2DivMulISqrt3'2'3.eq.One
import Lemma.Complex.PowAddDivNeg1'2DivMulISqrt3'2.eq.PowAddDivNeg1'2DivMulISqrt3'2EMod3
import Lemma.Complex.AddPowPowPowPow.eq.Neg
import Lemma.Complex.MulMulPowSSubDivS_2Div13PowAddDivS.eq.DivNeg_3.EqSub_IteEqMul_Ceil_0_IteGtAddArgS_Pi_Neg1.Eq_AddDivMul4Pow_327Pow_2
import Notation.Algebra.Power
open Complex
open Complex (I)


@[path]
private lemma main
  {x p q δ A B ω : ℂ}
  {D : ℤ}
-- given
  (h_δ : δ = 4 * p³ / 27 + q²)
  (h_A : A = (δ ^ (1 / 2 : ℂ) / 2 - q / 2) ^ (1 / 3 : ℂ))
  (h_B : B = (-δ ^ (1 / 2 : ℂ) / 2 - q / 2) ^ (1 / 3 : ℂ))
  (h_ω : ω = -1 / 2 + I * √3 / 2)
  (h_D : D = ⌈3 * arg (-p / 3) / (π * 2) - 1 / 2⌉ - (if p * (⌈(arg (δ ^ (1 / 2 : ℂ) - q) + arg (-δ ^ (1 / 2 : ℂ) - q)) / (2 * π) - 1 / 2⌉ : ℂ) = 0 then 0 else if arg (δ ^ (1 / 2 : ℂ) - q) + arg (-δ ^ (1 / 2 : ℂ) - q) > π then 1 else -1))
  (h : x³ + p * x + q = 0) :
-- imply
  (D = 0 → x = A + B ∨ x = A * ω + B * ~ω ∨ x = A * ~ω + B * ω) ∧
  (D % 3 = 1 → x = A * ω + B ∨ x = A * ~ω + B * ~ω ∨ x = A + B * ω) ∧
  (D % 3 = 2 → x = A * ~ω + B ∨ x = A + B * ~ω ∨ x = A * ω + B * ω) := by
-- proof
  have hK := MulMulPowSSubDivS_2Div13PowAddDivS.eq.DivNeg_3.EqSub_IteEqMul_Ceil_0_IteGtAddArgS_Pi_Neg1.Eq_AddDivMul4Pow_327Pow_2 h_δ h_D.symm
  have hsum := AddPowPowPowPow.eq.Neg (q := q) (δ := δ)
  rw [← h_A, ← h_B, ← h_ω] at hK
  rw [← h_A, ← h_B] at hsum
  have hω2 : ω² + ω + 1 = 0 := h_ω ▸ AddAddSquareAddDivNeg1'2DivMulISqrt3'2AddDivNeg1'2DivMulISqrt3'2'1.eq.Zero
  have hω3 : ω³ = 1 := h_ω ▸ PowAddDivNeg1'2DivMulISqrt3'2'3.eq.One
  have hc : ~ω = ω² := h_ω ▸ ConjAddDivNeg1'2DivMulISqrt3'2.eq.SquareAddDivNeg1'2DivMulISqrt3'2
  have hWm : ω ^ D = ω ^ (D % 3) := h_ω ▸ PowAddDivNeg1'2DivMulISqrt3'2.eq.PowAddDivNeg1'2DivMulISqrt3'2EMod3
  have hW3 : (ω ^ D)³ = 1 := h_ω ▸ PowPowAddDivNeg1'2DivMulISqrt3'2'3.eq.One
  set W := ω ^ D with hW_def
  have fac : (x - (A * W + B)) * (x - (A * W * ω + B * ω²)) * (x - (A * W * ω² + B * ω)) = 0 := by
    linear_combination -(-A * W - B + x) * (-A² * W² * ω + A² * W² - A * B * W * ω² + A * B * W * ω - A * B * W + A * W * x - B² * ω + B² + B * x) * hω2 + h - 3 * x * hK - A³ * hW3 - hsum
  rw [hc]
  obtain h12 | h3 := mul_eq_zero.mp fac
  ·
    obtain h1 | h2 := mul_eq_zero.mp h12
    ·
      have e1 : x = A * W + B := by linear_combination h1
      refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
      ·
        rw [hW_def, hd, zpow_zero] at e1
        left; linear_combination e1
      ·
        rw [hWm, hd, zpow_one] at e1
        left; linear_combination e1
      ·
        rw [hWm, hd, zpow_ofNat] at e1
        left; linear_combination e1
    ·
      have e2 : x = A * W * ω + B * ω² := by linear_combination h2
      refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
      ·
        rw [hW_def, hd, zpow_zero] at e2
        right; left; linear_combination e2
      ·
        rw [hWm, hd, zpow_one] at e2
        right; left; linear_combination e2
      ·
        rw [hWm, hd, zpow_ofNat] at e2
        right; left; linear_combination e2 + A * hω3
  ·
    have e3 : x = A * W * ω² + B * ω := by linear_combination h3
    refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
    ·
      rw [hW_def, hd, zpow_zero] at e3
      right; right; linear_combination e3
    ·
      rw [hWm, hd, zpow_one] at e3
      right; right; linear_combination e3 + A * hω3
    ·
      rw [hWm, hd, zpow_ofNat] at e3
      right; right; linear_combination e3 + A * ω * hω3


-- created on 2018-11-15
-- updated on 2026-12-17
