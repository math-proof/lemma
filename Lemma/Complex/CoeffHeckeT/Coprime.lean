import Initialize.Tactic.Attr.Basic
import Theorem.ModularForm.HeckeOperator
open ModularForm


private lemma coeffHeckeT_comm
  {p q : ℕ}
-- given
  (k : ℤ)
  (h_pq : Nat.Coprime p q)
  (a : ℕ → ℂ) :
-- imply
  coeffHeckeT k p (coeffHeckeT k q a) = coeffHeckeT k q (coeffHeckeT k p a) := by
-- proof
  funext n
  simp only [coeffHeckeT_apply]
  have hq : q ∣ n * p ↔ q ∣ n := h_pq.symm.dvd_mul_right
  have hp : p ∣ n * q ↔ p ∣ n := h_pq.dvd_mul_right
  have h_pq' : ∀ {m : ℕ}, p ∣ m → (q ∣ m / p ↔ p * q ∣ m) := fun h =>
    Nat.dvd_div_iff_mul_dvd h
  have hqp' : ∀ {m : ℕ}, q ∣ m → (p ∣ m / q ↔ q * p ∣ m) := fun h =>
    Nat.dvd_div_iff_mul_dvd h
  if hpn : p ∣ n then
    if hqn : q ∣ n then
      have h_pqn : p * q ∣ n := h_pq.mul_dvd_of_dvd_of_dvd hpn hqn
      rw [ite_eq_left (hq.mpr hqn), ite_eq_left hpn, ite_eq_left ((h_pq' hpn).mpr h_pqn), ite_eq_left (hp.mpr hpn),
        ite_eq_left hqn, ite_eq_left ((hqp' hqn).mpr (mul_comm p q ▸ h_pqn)),
        Nat.mul_right_comm, Nat.div_mul_right_comm hqn, Nat.div_mul_right_comm hpn,
        Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm q p]
      ring
    else
      have h1 : ¬ q ∣ n / p := fun h => hqn (Nat.dvd_trans (Nat.dvd_mul_left q p) ((h_pq' hpn).mp h))
      rw [ite_eq_right (fun h => hqn (hq.mp h)), ite_eq_left hpn, ite_eq_right h1, ite_eq_left (hp.mpr hpn), ite_eq_right hqn,
        Nat.mul_right_comm, Nat.div_mul_right_comm hpn]
      ring
  else
    if hqn : q ∣ n then
      have h1 : ¬ p ∣ n / q := fun h => hpn (Nat.dvd_trans (Nat.dvd_mul_left p q) ((hqp' hqn).mp h))
      rw [ite_eq_left (hq.mpr hqn), ite_eq_right hpn, ite_eq_right (fun h => hpn (hp.mp h)), ite_eq_left hqn, ite_eq_right h1,
        Nat.mul_right_comm, Nat.div_mul_right_comm hqn]
      ring
    else
      rw [ite_eq_right (fun h => hqn (hq.mp h)), ite_eq_right hpn, ite_eq_right (fun h => hpn (hp.mp h)), ite_eq_right hqn,
        Nat.mul_right_comm]
/--
[ModularForm_coeffHeckeT_comm](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_ModularForm_coeffHeckeT_comm.lean)
-/
@[path]
private lemma main
  {k : ℤ}
  {p q : ℕ}
  {a : ℕ → ℂ}
-- given
  (h_pq : Nat.Coprime p q) :
-- imply
  ModularForm.coeffHeckeT k p (ModularForm.coeffHeckeT k q a) = ModularForm.coeffHeckeT k q (ModularForm.coeffHeckeT k p a) :=
-- proof
  coeffHeckeT_comm k h_pq a


-- created on 2026-10-23
-- updated on 2026-12-16
