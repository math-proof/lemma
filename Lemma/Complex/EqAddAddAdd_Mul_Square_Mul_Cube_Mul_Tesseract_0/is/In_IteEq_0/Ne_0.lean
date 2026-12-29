import Lemma.Complex.Eq0Add_Pow_4.is.In_Ite_FinsetSSubS__SubS
open Complex


/--
attribute generated:
- [path](?lemma=Complex.EqAddAddAdd_Mul_Square_Mul_Cube_Mul_Tesseract_0.is.In_IteEq_0.Ne_0)
- [comm](?lemma=Complex.In_IteEq_0.Ne_0.is.EqAddAddAdd_Mul_Square_Mul_Cube_Mul_Tesseract_0)
- [mp](?lemma=Complex.In_IteEq_0.Ne_0.of.EqAddAddAdd_Mul_Square_Mul_Cube_Mul_Tesseract_0)
- [mpr](?lemma=Complex.EqAddAddAdd_Mul_Square_Mul_Cube_Mul_Tesseract_0.of.In_IteEq_0.Ne_0)
-/
@[path, comm, mp, mpr]
private lemma main
  {x a b c d e : ℂ}
-- given
  (h_a : a ≠ 0) :
-- imply
  e + d * x + c * x² + b * x³ + a * x⁴ = 0 ↔
    let a' := b / a
    let b' := c / a
    let c' := d / a
    let d' := e / a
    let α := b' - 3 * a'² / 8
    let β := a'³ / 8 + c' - a' * b' / 2
    let γ := a'² * b' / 16 + d' - 3 * a'⁴ / 256 - a' * c' / 4
    x ∈ (if β = 0 then
      let Δ := α² - 4 * γ
      ({√((√Δ - α) / 2) - a' / 4, √((-√Δ - α) / 2) - a' / 4, -√((√Δ - α) / 2) - a' / 4, -√((-√Δ - α) / 2) - a' / 4} : Set ℂ)
    else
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
      ({(√(2 * β / √y₀ - y₁) - √y₀) / 2 - a' / 4, (-√(2 * β / √y₀ - y₁) - √y₀) / 2 - a' / 4, (√(-2 * β / √y₀ - y₁) + √y₀) / 2 - a' / 4, (-√(-2 * β / √y₀ - y₁) + √y₀) / 2 - a' / 4} : Set ℂ)) :=
-- proof
  have := h_a
  Iff.trans (by grind) Eq0Add_Pow_4.is.In_Ite_FinsetSSubS__SubS


-- created on 2018-11-29
-- updated on 2026-12-17
