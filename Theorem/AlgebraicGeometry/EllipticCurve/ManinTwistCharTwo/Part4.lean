module
public import Theorem.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo.Part3


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/AlgebraicGeometry/EllipticCurve/ManinTwistCharTwo.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/
/-!
# Manin's elementary proof in characteristic two

This file packages the ordinary and supersingular normal-form cases, following
Chahal--Soomro--Top, *Rocky Mountain J. Math.* 44 (2014).
-/
namespace MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo

noncomputable section

open Polynomial

open scoped CharTwo

open MathlibExt.AlgebraicGeometry.EllipticCurve.ManinProjectiveDegree

universe u

variable {F : Type u} [Field F]

lemma charTwoFiber_card_eq_two [Finite F] [CharP F 2]
    {b c r : F} (hb : b ≠ 0) (hr : r ^ 2 + b * r = c) :
    Nat.card (charTwoFiber b c) = 2 := by
  classical
  have htwo : (2 : F) = 0 := CharTwo.two_eq_zero
  have hrb : (r + b) ^ 2 + b * (r + b) = c := by
    linear_combination hr + (r * b + b ^ 2) * htwo
  have hbr : r + b ≠ r := by
    intro h
    apply hb
    linear_combination h
  let e : charTwoFiber b c ≃ Bool :=
    { toFun := fun y ↦ if y.1 = r then true else false
      invFun := fun value ↦ match value with
        | true => ⟨r, hr⟩
        | false => ⟨r + b, hrb⟩
      left_inv := by
        intro y
        have hfactor : (y.1 + r) * (y.1 + r + b) = 0 := by
          linear_combination y.property + hr + (y.1 * r + c) * htwo
        have hy : y.1 = r ∨ y.1 = r + b := by
          obtain h | h := mul_eq_zero.mp hfactor
          · left
            simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h
          · right
            have hyr : y.1 + r = b := by
              simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h
            calc
              y.1 = (y.1 + r) + r := by
                rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
              _ = b + r := by rw [hyr]
              _ = r + b := add_comm _ _
        apply Subtype.ext
        obtain hy | hy := hy
        · simp [hy]
        · simp [hy, hbr]
      right_inv := by
        intro value
        cases value <;> simp [hbr] }
  simpa using Nat.card_congr e

lemma charTwoFiber_card_eq_zero [Finite F] (b c : F)
    (hempty : ¬∃ y, y ^ 2 + b * y = c) :
    Nat.card (charTwoFiber b c) = 0 := by
  let _ : IsEmpty (charTwoFiber b c) := ⟨fun y ↦ hempty ⟨y.1, y.property⟩⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

private def localQuadratic (b c : F) : F[X] :=
  X ^ 2 + C b * X + C c

private def localQuotient (b c : F) : ℕ → F[X]
  | 0 => 0
  | e + 1 =>
      localQuadratic b c * localQuotient b c e ^ 2 +
        C (b ^ (2 ^ (e + 1) - 2))

private lemma local_frobenius_polynomial_mod_quadratic [CharP F 2]
    (b c : F) (e : ℕ) :
    X ^ (2 ^ e) + C (b ^ (2 ^ e - 1)) * X + C (frobeniusValue c b e) =
      localQuadratic b c * localQuotient b c e := by
  induction e with
  | zero => simp [frobeniusValue, localQuotient,
    CharTwo.add_self_eq_zero]
  | succ e ih =>
    let q := 2 ^ e
    have hq : 2 ^ (e + 1) = 2 * q := by simp [q, pow_succ, mul_comm]
    have hqpos : 0 < q := by simp [q]
    have hbpow : (b ^ (q - 1)) ^ 2 = b ^ (2 * q - 2) := by
      rw [← pow_mul]
      congr 1
      omega
    have hbnext : b ^ (2 * q - 2) * b = b ^ (2 * q - 1) := by
      calc
        b ^ (2 * q - 2) * b = b ^ (2 * q - 2 + 1) := (pow_succ _ _).symm
        _ = b ^ (2 * q - 1) := by congr 1; omega
    rw [frobeniusValue, localQuotient, hq]
    rw [show X ^ (2 * q) = (X ^ q) ^ 2 by
      rw [← pow_mul]
      congr 1
      omega]
    rw [show C (b ^ (2 * q - 1)) * X =
      C (b ^ (2 * q - 2)) * (C b * X) by
        calc
          C (b ^ (2 * q - 1)) * X =
            C (b ^ (2 * q - 2) * b) * X := by rw [hbnext]
          _ = (C (b ^ (2 * q - 2)) * C b) * X := by rw [map_mul]
          _ = C (b ^ (2 * q - 2)) * (C b * X) := by ring]
    rw [show C (frobeniusValue c b e ^ 2 + b ^ (2 * q - 2) * c) =
      C (frobeniusValue c b e) ^ 2 +
        C (b ^ (2 * q - 2)) * C c by simp]
    rw [show C (b ^ (2 * q - 2)) = C (b ^ (q - 1)) ^ 2 by
      rw [← map_pow, hbpow]]
    calc
      (X ^ q) ^ 2 + C (b ^ (q - 1)) ^ 2 * (C b * X) +
        (C (frobeniusValue c b e) ^ 2 +
          C (b ^ (q - 1)) ^ 2 * C c) =
        (X ^ q + C (b ^ (q - 1)) * X +
          C (frobeniusValue c b e)) ^ 2 +
            C (b ^ (q - 1)) ^ 2 * localQuadratic b c := by
        rw [CharTwo.add_sq, CharTwo.add_sq]
        unfold localQuadratic
        have htwo : (2 : F[X]) = 0 := CharTwo.two_eq_zero
        linear_combination
          -(X ^ 2 * C (b ^ (q - 1)) ^ 2) * htwo
      _ = (localQuadratic b c * localQuotient b c e) ^ 2 +
        C (b ^ (q - 1)) ^ 2 * localQuadratic b c := by
        rw [show X ^ q + C (b ^ (q - 1)) * X +
          C (frobeniusValue c b e) =
            localQuadratic b c * localQuotient b c e by
              simpa only [q] using ih]
      _ = localQuadratic b c *
        (localQuadratic b c * localQuotient b c e ^ 2 +
          C (b ^ (q - 1)) ^ 2) := by ring

lemma exists_mem_charTwoFiber_of_value_eq_zero [Finite F] [CharP F 2]
    {b c : F} (hb : b ≠ 0)
    (hvalue : frobeniusValue c b (charTwoExponent (F := F)) = 0) :
    ∃ y, y ^ 2 + b * y = c := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hbq1 : b ^ (Nat.card F - 1) = 1 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card_sub_one_eq_one b hb
  have hmod := local_frobenius_polynomial_mod_quadratic b c
    (charTwoExponent (F := F))
  rw [← card_eq_two_pow (F := F), hbq1, hvalue] at hmod
  simp only [map_one, one_mul, map_zero, add_zero] at hmod
  have hdiv : localQuadratic b c ∣ (X ^ Nat.card F + X : F[X]) :=
    ⟨localQuotient b c (charTwoExponent (F := F)), hmod⟩
  have hsplit_poly : (X ^ Nat.card F + X : F[X]).Splits := by
    rw [Polynomial.splits_iff_card_roots]
    rw [@Nat.card_eq_fintype_card F fintypeF]
    have hrewrite : (X ^ Fintype.card F + X : F[X]) =
        X ^ Fintype.card F - X := by
      simp only [sub_eq_add_neg, CharTwo.neg_eq]
    rw [hrewrite, FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
    simp
  have hpoly_ne_zero : (X ^ Nat.card F + X : F[X]) ≠ 0 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    have hne : (X ^ Fintype.card F - X : F[X]) ≠ 0 :=
      FiniteField.X_pow_card_sub_X_ne_zero F Fintype.one_lt_card
    simpa only [sub_eq_add_neg, CharTwo.neg_eq] using hne
  have hsplit : (localQuadratic b c).Splits :=
    hsplit_poly.of_dvd hpoly_ne_zero hdiv
  have hnatDegree : (localQuadratic b c).natDegree = 2 := by
    unfold localQuadratic
    exact (Polynomial.isMonicOfDegree_add_add_two b c).natDegree_eq
  have hdegree : (localQuadratic b c).degree ≠ 0 := by
    apply Polynomial.degree_ne_of_natDegree_ne
    rw [hnatDegree]
    norm_num
  obtain ⟨y, hy⟩ := hsplit.exists_eval_eq_zero hdegree
  refine ⟨y, ?_⟩
  unfold localQuadratic at hy
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy
  have hy' : y ^ 2 + b * y = -c := eq_neg_of_add_eq_zero_left hy
  simpa only [CharTwo.neg_eq] using hy'

lemma charTwoFiber_card_eq_two_of_value_eq_zero [Finite F] [CharP F 2]
    {b c : F} (hb : b ≠ 0)
    (hvalue : frobeniusValue c b (charTwoExponent (F := F)) = 0) :
    Nat.card (charTwoFiber b c) = 2 := by
  obtain ⟨y, hy⟩ := exists_mem_charTwoFiber_of_value_eq_zero hb hvalue
  exact charTwoFiber_card_eq_two hb hy

lemma charTwoFiber_card_eq_zero_of_value_eq [Finite F] [CharP F 2]
    {b c : F} (hb : b ≠ 0)
    (hvalue : frobeniusValue c b (charTwoExponent (F := F)) = b) :
    Nat.card (charTwoFiber b c) = 0 := by
  apply charTwoFiber_card_eq_zero
  rintro ⟨y, hy⟩
  have hzero := frobeniusValue_eq_zero_of_mem_fiber hb hy
  exact hb (hvalue ▸ hzero)

end
end MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo
