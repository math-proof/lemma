import Lemma.Nat.EqMod.of.Lt
import Lemma.Nat.LtDiv.of.Lt_Mul
import Lemma.Nat.LtMod.of.Ne_0
import Lemma.Nat.ModDivMod_Mul.eq.ModDiv
import Lemma.Nat.Mul.eq.Zero.is.OrEqS_0
open Nat


@[path]
private lemma main
-- given
  (m n d : ℕ) :
-- imply
  m % (n * d) / n = m / n % d := by
-- proof
  if h : n * d = 0 then
    obtain h_0 | h_0 := OrEqS_0.of.Mul.eq.Zero h <;>
    .
      subst h_0
      simp
  else
    rw [← ModDivMod_Mul.eq.ModDiv]
    rw [mul_comm (a := d)]
    apply Eq.symm
    apply EqMod.of.Lt
    apply LtDiv.of.Lt_Mul.left
    apply LtMod.of.Ne_0 h

@[path]
private lemma Comm
-- given
  (m n d : ℕ) :
-- imply
  m % (d * n) / n = m / n % d := by
-- proof
  rw [mul_comm (a := d)]
  apply main


-- created on 2025-11-22
-- updated on 2026-12-04
