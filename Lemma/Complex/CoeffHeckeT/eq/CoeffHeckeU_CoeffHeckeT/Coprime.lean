import Initialize.Tactic.Attr.Basic
import Theorem.ModularForm.HeckeOperator
open ModularForm


private lemma coeffHeckeT_coeffHeckeU_comm
  {p q : ℕ}
-- given
  (k : ℤ)
  (h_pq : Nat.Coprime p q)
  (a : ℕ → ℂ) :
-- imply
  coeffHeckeT k p (coeffHeckeU q a) = coeffHeckeU q (coeffHeckeT k p a) := by
-- proof
  funext n
  simp only [coeffHeckeT_apply, coeffHeckeU_apply]
  have hiff : p ∣ n * q ↔ p ∣ n := h_pq.dvd_mul_right
  if hpn : p ∣ n then
    rw [ite_eq_left hpn, ite_eq_left (hiff.mpr hpn), Nat.mul_right_comm, Nat.div_mul_right_comm hpn]
  else
    rw [ite_eq_right hpn, ite_eq_right (fun h => hpn (hiff.mp h)), Nat.mul_right_comm]
/--
[ModularForm_coeffHeckeT_coeffHeckeU_comm](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_ModularForm_coeffHeckeT_coeffHeckeU_comm.lean)
-/
@[path]
private lemma main
  {k : ℤ}
  {p q : ℕ}
  {a : ℕ → ℂ}
-- given
  (h_pq : Nat.Coprime p q) :
-- imply
  ModularForm.coeffHeckeT k p (ModularForm.coeffHeckeU q a) = ModularForm.coeffHeckeU q (ModularForm.coeffHeckeT k p a) :=
-- proof
  coeffHeckeT_coeffHeckeU_comm k h_pq a


-- created on 2026-10-23
-- updated on 2026-12-16
