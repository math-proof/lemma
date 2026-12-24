import Lemma.Complex.ArgDiv.eq.Arg.Gt_0
import Lemma.Complex.Eq0Add_Pow_3.is.In_Finset_AddSMulS.of.EqNeg_MulMul3.EqNeg_AddPowS_3
import Lemma.Complex.Eq_Mul_Pow.EqPowS_3
import Lemma.Complex.EqSquareSqrt
open Complex


/--
attribute generated:
- [path](?lemma=Complex.Eq0Add_Pow_3.is.In_Finset_AddSMulS)
- [comm](?lemma=Complex.In_Finset_AddSMulS.is.Eq0Add_Pow_3)
- [mp](?lemma=Complex.ImpEq_0OrEq_Add.et.ImpEqMod_31Or_OrEqS_Add.et.ImpEqMod_2OrEq_AddMul_Conj.EqAddAddPow_Mul.Eq_Sub_IteEqMul_Ceil_0_IteGtAddArgSPi_Neg1.Eq_AddDivS.Eq_PowSubDivS_Div13.Eq_PowSubDivS_Div13.Eq_AddDivMul4Pow_27Pow_2)
- [mpr](?lemma=Complex.EqAddAddPow_3Mul.Eq_Add_PowSubDivS_2Div13.EqSub_IteEqMul_Ceil_0_IteGtAddArgS_Pi_Neg1.Eq_AddDivMul4Pow_327Pow_2)

Cardano's formula for solving cubic equations
-/
@[path, comm, mp, mpr]
private lemma main
  {x p q : ℂ} :
-- imply
  q + p * x + x³ = 0 ↔
    let δ := 4 * p³ / 27 + q²
    let A := ∛((-q + √δ) / 2)
    let B := ∛((-q - √δ) / 2)
    let ω := (I * (2 * π / 3)).exp
    let k := ⌈3 * arg (-p) / (2 * π) - 1 / 2⌉ - ⌈3 * arg (A * B) / (2 * π) - 1 / 2⌉
    x ∈ ({A * ω ^ k + B, A * ω ^ (k - 1) + B * ω, A * ω ^ (k + 1) + B * ~ω} : Set ℂ) := by
-- proof
  extract_lets δ A B ω k
  have hA3 : A³ = (-q + √δ) / 2 := by
    simp [A, Root.cubic]
  have hB3 : B³ = (-q - √δ) / 2 := by
    simp [B, Root.cubic]
  have hA3B3 : A³ + B³ = -q := by
    rw [hA3, hB3]
    ring
  have hωexp : (I * (2 * π / 3)).exp = ω := rfl
  have hωne : ω ≠ 0 := by
    apply exp_ne_zero
  apply (Eq0Add_Pow_3.is.In_Finset_AddSMulS.of.EqNeg_MulMul3.EqNeg_AddPowS_3 (A := A * ω ^ k) (B := B) _ _).trans
  .
    simp only [hωexp]
    have : A * ω ^ k * ~ω + B * ω = A * ω ^ (k - 1) + B * ω := by
      rw [mul_assoc, ← inv_eq_of_mul_eq_one_right Mul_Conj.eq.One, ← zpow_neg_one, ← zpow_add₀ hωne, sub_eq_add_neg]
    have : A * ω ^ (k + 1) + B * ~ω = A * ω ^ k * ω + B * ~ω := by
      rw [mul_assoc, ← zpow_add_one₀ hωne]
    aesop
  ·
    have : (ω ^ k) ^ (3 : ℕ) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, Pow_3.eq.One, one_zpow]
    rw [mul_pow, this, mul_one, hA3B3]
  ·
    have hmul : (-q + √δ) / 2 * ((-q - √δ) / 2) = -(δ - q²) / 4 := calc
      _ = -(√δ / 2 * (√δ / 2) - q / 2 * (q / 2)) := by
        ring
      _ = -(√δ * √δ / 4 - q² / 4) := by
        ring
      _ = -(δ / 4 - q² / 4) := by
        rw [(by simpa [pow_two] using (EqSquareSqrt : (√δ)² = δ) : √δ * √δ = δ)]
      _ = -(δ - q²) / 4 := by
        ring
    have hδ : δ - q² = 4 * p³ / 27 := by simp [δ]
    have hAB : (A * B)³ = (-p / 3)³ := by
      rw [mul_pow, hA3, hB3, hmul, hδ]
      ring
    have h := Eq_Mul_Pow.EqPowS_3 (A := A * B) (B := -p / 3) hAB
    simp only [hωexp] at h
    calc
      _ = 3 * (A * B * ω ^ k) := by
        ring
      _ = 3 * (-p / 3 * ω ^ (-k) * ω ^ k) := by
        rw [h]
        erw [ArgDiv.eq.Arg.Gt_0 (by norm_num)]
        simp [k]
      _ = 3 * (-p / 3) := by
        rw [mul_assoc, ← zpow_add₀ hωne]
        simp [neg_add_cancel]
      _ = -p := by
        ring


-- created on 2018-11-20
-- updated on 2026-12-17
