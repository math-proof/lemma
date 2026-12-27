import Initialize.Tactic.Attr.Basic
import Theorem.ModularForm.HeckeOperator
open ModularForm


private lemma eq_zero_of_coeffHecke_eigen_of_apply_one_eq_zero'
  {k : ℤ} {N : ℕ} {a c : ℕ → ℂ}
-- given
  (h_T : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ, ModularForm.coeffHeckeT k p a n = c p * a n)
  (h_U : ∀ p : ℕ, p.Prime → p ∣ N → ∀ n : ℕ, ModularForm.coeffHeckeU p a n = c p * a n)
  (h_zero : a 1 = 0) :
-- imply
  ∀ n : ℕ, n ≠ 0 → a n = 0 := by
-- proof
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    if hlt : n < 2 then
      obtain rfl : n = 1 := by omega
      exact h_zero
    else
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
      obtain ⟨m, rfl⟩ := hpn
      have hm0 : m ≠ 0 := by rintro rfl; simp at hn
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      have hmlt : m < p * m := by nlinarith [hp.two_le]
      have ham : a m = 0 := ih m hmlt hm0
      if hpN : p ∣ N then
        have h := h_U p hp hpN m
        rwa [ModularForm.coeffHeckeU_apply, ham, mul_zero, mul_comm m p] at h
      else
        have h := h_T p hp hpN m
        rw [ModularForm.coeffHeckeT_apply, ham, mul_zero, mul_comm m p] at h
        if hpm : p ∣ m then
          obtain ⟨q, rfl⟩ := hpm
          have hq0 : q ≠ 0 := by rintro rfl; simp at hm0
          have hqlt : q < p * (p * q) := by
            have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
            nlinarith [hp.two_le]
          have haq : a q = 0 := ih q hqlt hq0
          rwa [ite_eq_left (dvd_mul_right p q), Nat.mul_div_cancel_left q hp.pos, haq, mul_zero,
            add_zero] at h
        else
          rwa [ite_eq_right hpm, add_zero] at h
/--
[ModularForm_eq_zero_of_coeffHecke_eigen_of_apply_one_eq_zero](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_ModularForm_eq_zero_of_coeffHecke_eigen_of_apply_one_eq_zero.lean)
-/
@[path]
private lemma main
  {k : ℤ}
  {N : ℕ}
  {a c : ℕ → ℂ}
-- given
  (h_T : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ, ModularForm.coeffHeckeT k p a n = c p * a n)
  (h_U : ∀ p : ℕ, p.Prime → p ∣ N → ∀ n : ℕ, ModularForm.coeffHeckeU p a n = c p * a n)
  (h_zero : a 1 = 0) :
-- imply
  ∀ n : ℕ, n ≠ 0 → a n = 0 :=
-- proof
  eq_zero_of_coeffHecke_eigen_of_apply_one_eq_zero' h_T h_U h_zero


-- created on 2026-10-23
-- updated on 2026-12-16
