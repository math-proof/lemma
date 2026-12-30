module
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Def.NumberTheory.QuadraticForms.ThreeSquares
public import Theorem.Nat.QuadraticForms.ThreeSquares
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.FieldTheory.Finite.Basic
public import Def.NumberTheory.QuadraticForms.ThreeSquaresLegendreRecursion.Part14
public import Abbrev.MetaMathlibExt.Type.Nat
public import Abbrev.MetaMathlibExt.Type.ZMod.Nat


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticForms/ThreeSquaresLegendreRecursion.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
namespace MetaMathlibExt
private lemma r3leg_sqrtPairs_card {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (Δ : ZMod p) :
    (Fintype.card (r3legSqrtPairs p Δ) : ℤ) =
      1 + ((p : ℤ) - 1) * (1 + quadraticChar (ZMod p) Δ) := by
  classical
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hsqrt : (Fintype.card (r3legSqrts p Δ) : ℤ) =
      quadraticChar (ZMod p) Δ + 1 := by
    let s := {x : ZMod p | x ^ 2 = Δ}.toFinset
    let e : r3legSqrts p Δ ≃ ↥s := Equiv.subtypeEquiv (Equiv.refl _) (by
      intro x
      simp [s])
    have hc := Fintype.card_congr e
    rw [Fintype.card_coe] at hc
    rw [hc]
    simpa [s] using quadraticChar_card_sqrts hchar Δ
  have hu : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [Fintype.card_units, ZMod.card]
  have hcard := Fintype.card_congr (r3leg_sqrtPairEquiv Δ)
  rw [Fintype.card_option, Fintype.card_prod, hu] at hcard
  have hcard' : (Fintype.card (r3legSqrtPairs p Δ) : ℤ) =
      ((p - 1 : ℕ) : ℤ) * Fintype.card (r3legSqrts p Δ) + 1 := by
    exact_mod_cast hcard
  have hsub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  rw [hsub, hsqrt] at hcard'
  linear_combination hcard'

private lemma r3leg_binary_card_of_left_ne_zero {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (a b d : ZMod p) (ha : a ≠ 0) :
    (Fintype.card (r3legBinaryZeros p a b d) : ℤ) =
      1 + ((p : ℤ) - 1) *
        (1 + quadraticChar (ZMod p) (b ^ 2 - a * d)) := by
  rw [Fintype.card_congr (r3leg_binarySqrtEquiv a b d ha)]
  exact r3leg_sqrtPairs_card hp3 _

private lemma r3leg_zeroProd_card {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    (Fintype.card (r3legZeroProd p) : ℤ) = 2 * (p : ℤ) - 1 := by
  have hcard := Fintype.card_congr (r3leg_zeroProdEquiv (p := p))
  rw [Fintype.card_sum, ZMod.card, Fintype.card_units, ZMod.card] at hcard
  have hcard' : (Fintype.card (r3legZeroProd p) : ℤ) =
      (p : ℤ) + ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hcard
  have hsub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  rw [hsub] at hcard'
  linear_combination hcard'


lemma r3leg_binary_card {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (a b d : ZMod p) (hcoeff : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    (Fintype.card (r3legBinaryZeros p a b d) : ℤ) =
      1 + ((p : ℤ) - 1) *
        (1 + quadraticChar (ZMod p) (b ^ 2 - a * d)) := by
  by_cases ha : a = 0
  · subst a
    by_cases hd : d = 0
    · subst d
      have hb : b ≠ 0 := by tauto
      have h2b : (2 : ZMod p) * b ≠ 0 :=
        mul_ne_zero (by exact_mod_cast r3leg_two_ne_zero hp3) hb
      let e : r3legBinaryZeros p 0 b 0 ≃ r3legZeroProd p :=
        Equiv.subtypeEquiv (Equiv.refl _) (fun z => by
          change 0 * z.1 ^ 2 + 2 * b * z.1 * z.2 + 0 * z.2 ^ 2 = 0 ↔
            z.1 * z.2 = 0
          constructor
          · intro h
            have h' : ((2 : ZMod p) * b) * (z.1 * z.2) = 0 := by
              linear_combination h
            exact (mul_eq_zero.mp h').resolve_left h2b
          · intro h
            linear_combination ((2 : ZMod p) * b) * h)
      rw [Fintype.card_congr e, r3leg_zeroProd_card hp3]
      simp only [zero_mul, sub_zero]
      rw [quadraticChar_sq_one' hb]
      ring
    · have hswap := r3leg_binary_card_of_left_ne_zero hp3 d b 0 hd
      rw [Fintype.card_congr (r3leg_binarySwapEquiv 0 b d)]
      simpa [mul_comm] using hswap
  · exact r3leg_binary_card_of_left_ne_zero hp3 a b d ha

end MetaMathlibExt
