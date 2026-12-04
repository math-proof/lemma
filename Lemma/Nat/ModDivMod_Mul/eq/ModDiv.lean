import Lemma.Nat.DivAddMul.eq.Add_Div.of.Ne_0
import Lemma.Nat.EqAddMulDiv
import Lemma.Nat.Div.of.Eq
import Lemma.Nat.Mod.of.Eq
import Lemma.Nat.MulMul.eq.Mul_Mul
open Nat


@[path]
private lemma main
-- given
  (n k d : ℕ) :
-- imply
  n % (d * k) / k % d = n / k % d := by
-- proof
  if h_k : k = 0 then
    subst h_k
    simp
  else
    have := EqAddMulDiv n (k * d)
    have := Div.of.Eq this k
    rw [mul_comm (a := k)] at this
    rw [Mul_Mul.eq.MulMul] at this
    rw [DivAddMul.eq.Add_Div.of.Ne_0 h_k] at this
    have := Mod.of.Eq this d
    simp at this
    assumption

@[path]
private lemma Comm
-- given
  (n k d : ℕ) :
-- imply
  n % (k * d) / k % d = n / k % d := by
-- proof
  rw [← main n k d]
  rw [mul_comm]


-- created on 2025-11-16
-- updated on 2026-12-04
