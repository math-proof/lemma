module
public import Mathlib
public import Instance.Analysis.Section_2_2_api
public import Abbrev.Analysis.Section_2_3.Part2
public import Instance.HomogeneousPow.Nat
public import Lemma.Nat.EqMul__0
public import Theorem.Nat.Mul.eq.AddMul
public import Theorem.Nat.Mul1.eq.Add0
public import Lemma.Nat.Eq1Mul
public import Theorem.Nat.Mul2.eq.AddAdd0
public import Lemma.Nat.Eq_Mul1
public import Lemma.Nat.MulAddEqAddMulS
public import Lemma.Nat.EqAddMulAddMulS
public import Lemma.Nat.Mul.lt.Mul.of.IsPos.Lt
public import Theorem.Nat.Mul.gt.Mul.of.IsPos.Gt
public import Lemma.Nat.LtMulS.of.IsPos.Lt
public import Lemma.Nat.GtMul.of.IsPos.Gt
public import Lemma.Nat.Eq.of.IsPos.Mul
public import Lemma.Nat.EqPow_01
public import Lemma.Nat.EqPow0_1
public import Lemma.Nat.AppendPow.eq.MulPow
public import Lemma.Nat.EqPow_1
public import Abbrev.Analysis.Section_2_3_api


public section

namespace Chapter2

instance Nat.instCommSemiring : CommSemiring Nat where
  left_distrib := mul_add
  right_distrib := add_mul
  zero_mul := zero_mul
  mul_zero := mul_zero
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_comm := mul_comm

end Chapter2
