import Initialize.Tactic.Attr.Basic
import Theorem.ModularForm.HeckeOperator
open ModularForm


private lemma coeffHecke_eigenvalue_eq_apply_of_apply_one_eq_one'
  {k : ℤ} {N : ℕ} {a c : ℕ → ℂ}
-- given
  (h_T : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ, ModularForm.coeffHeckeT k p a n = c p * a n)
  (h_U : ∀ p : ℕ, p.Prime → p ∣ N → ∀ n : ℕ, ModularForm.coeffHeckeU p a n = c p * a n)
  (h_one : a 1 = 1) :
-- imply
  ∀ p : ℕ, p.Prime → c p = a p := by
-- proof
  intro p hp
  if hpN : p ∣ N then
    have h := h_U p hp hpN 1
    rw [ModularForm.coeffHeckeU_apply, one_mul, h_one, mul_one] at h
    apply h.symm
  else
    have h := h_T p hp hpN 1
    rw [ModularForm.coeffHeckeT_apply, ite_eq_right hp.not_dvd_one, add_zero, one_mul, h_one, mul_one] at h
    apply h.symm
/--
[ModularForm_coeffHecke_eigenvalue_eq_apply_of_apply_one_eq_one](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_ModularForm_coeffHecke_eigenvalue_eq_apply_of_apply_one_eq_one.lean)
-/
@[path]
private lemma main
  {k : ℤ}
  {N : ℕ}
  {a c : ℕ → ℂ}
-- given
  (h_T : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ, ModularForm.coeffHeckeT k p a n = c p * a n)
  (h_U : ∀ p : ℕ, p.Prime → p ∣ N → ∀ n : ℕ, ModularForm.coeffHeckeU p a n = c p * a n)
  (h_one : a 1 = 1) :
-- imply
  ∀ p : ℕ, p.Prime → c p = a p :=
-- proof
  coeffHecke_eigenvalue_eq_apply_of_apply_one_eq_one' h_T h_U h_one


-- created on 2026-10-23
-- updated on 2026-12-16
