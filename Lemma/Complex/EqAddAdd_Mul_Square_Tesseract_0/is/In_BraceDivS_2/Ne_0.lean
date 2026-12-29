import Lemma.Complex.Eq0Add_Pow_3.is.In_Finset_SubSAddMulS
import Lemma.Complex.AddAddMulS.eq.SquareAdd_Div_Mul2Sqrt.EqSubSquare_MulMul4.Ne_0
import Lemma.Complex.EqAdd_Mul_Square_0.is.In_BraceDivS_Mul2.Ne_0
import Lemma.Complex.PowMul.eq.Mul_Pow.Gt_0
import Lemma.Rat.DivAdd.eq.AddDivS
import Lemma.Rat.DivSub.eq.SubDivS
import Lemma.Rat.Ne_Div_2.of.Eq0AddSubSub_Pow_3.Ne_0
open Complex Int Rat Set


/--
attribute generated:
- [path](?lemma=Complex.EqAddAdd_Mul_Square_Tesseract_0.is.In_BraceDivS_2.Ne_0)
- [comm](?lemma=Complex.In_BraceDivS_2.Ne_0.is.EqAddAdd_Mul_Square_Tesseract_0)
- [mp](?lemma=Complex.In_BraceDivS_2.Ne_0.of.EqAddAdd_Mul_Square_Tesseract_0)
- [mpr](?lemma=Complex.EqAddAdd_Mul_Square_Tesseract_0.of.In_BraceDivS_2.Ne_0)
-/
@[path, comm, mp, mpr]
private lemma main
  {x α β γ : ℂ}
-- given
  (h_β : β ≠ 0) :
-- imply
  γ + β * x + α * x² + x⁴ = 0 ↔
    let p := -4 * γ - α² / 3
    let q := -2 * α³ / 27 + 8 * α * γ / 3 - β²
    let δ := 4 * p³ / 27 + q²
    let A := ∛((-q + √δ) / 2)
    let B := ∛((-q - √δ) / 2)
    let k := ⌈3 * arg (-p) / (2 * π) - 1 / 2⌉ - ⌈3 * arg (A * B) / (2 * π) - 1 / 2⌉
    let ω := (I * (2 * π / 3)).exp
    let y := A * ω ^ k + B
    let y₀ := -2 * α / 3 + y
    let y₁ := 4 * α / 3 + y
    x ∈ ({(√(2 * β / √y₀ - y₁) - √y₀) / 2, (-√(2 * β / √y₀ - y₁) - √y₀) / 2, (√(-2 * β / √y₀ - y₁) + √y₀) / 2, (-√(-2 * β / √y₀ - y₁) + √y₀) / 2} : Set ℂ) := by
-- proof
  extract_lets p q δ A B k ω y y₀ y₁
  simp only [DivSub.eq.SubDivS, DivAdd.eq.AddDivS]
  let cr := -β² / 8 + α * γ / 2
  let ar := -α / 2
  let br := -γ
  let pc := br - ar² / 3
  let qc := 2 * ar³ / 27 - ar * br / 3 + cr
  let δc := 4 * pc³ / 27 + qc²
  let Ac := ∛((-qc + √δc) / 2)
  let Bc := ∛((-qc - √δc) / 2)
  have h8 : ∛(8 : ℂ) = 2 := by
    rw [(by norm_num : (8 : ℂ) = (2 : ℂ)³)]
    apply pow_cpow_nat_inv (by norm_num) <;>
    ·
      simp
      linarith [Real.pi_pos]
  have hsqrt : √δ = 8 * √δc := by
    have h64 : (64 : ℂ) ^ (2 : ℂ)⁻¹ = 8 := by
      rw [(by norm_num : (64 : ℂ) = (8 : ℂ)²)]
      apply pow_cpow_nat_inv (by norm_num) <;>
      ·
        simp
        linarith [Real.pi_pos]
    have hmul64 (w : ℂ) : ((64 : ℂ) * w) ^ (2 : ℂ)⁻¹ = (64 : ℂ) ^ (2 : ℂ)⁻¹ * w ^ (2 : ℂ)⁻¹ := by apply PowMul.eq.Mul_Pow.Gt_0 (by norm_num)
    simp only [Root.sqrt]
    grind
  have hmul8 (w : ℂ) : ∛((8 : ℂ) * w) = ∛(8 : ℂ) * ∛w := by apply PowMul.eq.Mul_Pow.Gt_0 (by norm_num)
  have hA : A = 2 * Ac := by grind
  have hB : B = 2 * Bc := by grind
  let z := Ac * ω ^ k + Bc - ar / 3
  have hcubic : cr + br * z + ar * z² + z³ = 0 := by
    apply Eq0Add_Pow_3.of.In_Finset_SubSAddMulS
    extract_lets
    apply Set.In_Finset.of.Or_OrEqS
    apply Or.inl
    simp only [z, k]
    conv in arg (A * B) =>
      rw [hA, hB]
      ring_nf
      rw [mul_comm]
      erw [ArgMul.eq.Arg.Gt_0 (by norm_num)]
    rw [(by grind : -p = 4 * -pc)]
    erw [ArgMul.eq.Arg.Gt_0 (by norm_num)]
  have hy₀z : y₀ = 2 * z - α := by grind
  have hy₁z : y₁ = 2 * z + α := by grind
  have hs2 : (√y₀)² = y₀ := EqSquareSqrt
  have hres : z³ - α * z² / 2 - γ * z + (α * γ / 2 - β² / 8) = 0 := by
    rw [← hcubic]
    simp only [cr, br, ar]
    ring
  have hsne : √y₀ ≠ 0 := by
    intro hs
    apply Ne_Div_2.of.Eq0AddSubSub_Pow_3.Ne_0 h_β hres
    have : y₀ = 0 := by
      rw [← EqSquareSqrt (x := y₀), hs]
      ring
    rw [hy₀z, sub_eq_zero] at this
    grind
  have hQ : γ + β * x + α * x² + x⁴ = (x² + √y₀ * x + z - β / (2 * √y₀)) * (x² - √y₀ * x + z + β / (2 * √y₀)) := calc
    _ = (x² + z)² - ((2 * z - α) * x² + -β * x + (z² - γ)) := by
      rw [Nat.SquareAdd.eq.AddAddSquareS_MulMul2]
      ring
    _ = (x² + z)² - (√(2 * z - α) * x + -β / (2 * √(2 * z - α)))² := by
      rw [AddAddMulS.eq.SquareAdd_Div_Mul2Sqrt.EqSubSquare_MulMul4.Ne_0 (x := x) (by grind) (by grind)]
    _ = (x² + z)² - (√y₀ * x - β / (2 * √y₀))² := by
      grind
    _ = (x² + √y₀ * x + z - β / (2 * √y₀)) * (x² - √y₀ * x + z + β / (2 * √y₀)) := by
      ring
  have hsum : x² + √y₀ * x + z - β / (2 * √y₀) = 0 ↔ x ∈ ({(√(2 * β / √y₀ - y₁) - √y₀) / 2, (-√(2 * β / √y₀ - y₁) - √y₀) / 2} : Set ℂ) := by
    have h := EqAdd_Mul_Square_0.is.In_BraceDivS_Mul2.Ne_0 (x := x) (a := (1 : ℂ)) (b := √y₀) (c := z - β / (2 * √y₀)) one_ne_zero
    extract_lets Δ at h
    have hDelta : Δ = 2 * β / √y₀ - y₁ := by
      simp only [Δ]
      rw [hs2, hy₀z, hy₁z]
      field_simp [hsne]
      ring
    rw [hDelta] at h
    convert h using 1 <;> grind
  have hdiff : x² - √y₀ * x + z + β / (2 * √y₀) = 0 ↔ x ∈ ({(√(-2 * β / √y₀ - y₁) + √y₀) / 2, (-√(-2 * β / √y₀ - y₁) + √y₀) / 2} : Set ℂ) := by
    have h := EqAdd_Mul_Square_0.is.In_BraceDivS_Mul2.Ne_0 (x := x) (a := (1 : ℂ)) (b := -√y₀) (c := z + β / (2 * √y₀)) one_ne_zero
    extract_lets Δ at h
    have hDelta : Δ = -2 * β / √y₀ - y₁ := by
      simp only [Δ]
      rw [SquareNeg.eq.Square, hs2, hy₀z, hy₁z]
      field_simp [hsne]
      ring
    rw [hDelta] at h
    convert h using 1 <;> grind
  simp only [DivSub.eq.SubDivS, DivAdd.eq.AddDivS] at hsum hdiff
  rw [hQ, Nat.Mul.eq.Zero.is.OrEqS_0, hsum, hdiff]
  simp
  tauto


-- created on 2018-11-27
-- updated on 2026-12-17
