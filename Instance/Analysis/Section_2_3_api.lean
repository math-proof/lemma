module
public import Mathlib
public import Instance.Analysis.Section_2_2_api
public import Abbrev.Analysis.Section_2_3.Part2
public import Instance.HomogeneousPow.Nat
public import Lemma.Nat.EqMul__0
public import Lemma.Nat.Mul.eq.AddMul
public import Lemma.Nat.Mul1.eq.Add0
public import Lemma.Nat.Eq1Mul
public import Lemma.Nat.Mul2.eq.AddAdd0
public import Lemma.Nat.Eq_Mul1
public import Lemma.Nat.MulAddEqAddMulS
public import Lemma.Nat.EqAddMulAddMulS
public import Lemma.Nat.Mul.lt.Mul.of.IsPos.Lt
public import Lemma.Nat.Mul.gt.Mul.of.IsPos.Gt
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
  left_distrib := Nat.mul_add
  right_distrib := Nat.add_mul
  zero_mul := Nat.zero_mul
  mul_zero a := by
    induction a using _root_.Nat.All.of.All_Nat_induction with
    | hbase => exact Nat.zero_mul _
    | hind a ih => rw [Nat.succ_mul, ih, add_zero]
  mul_assoc a b c := by
    induction a using _root_.Nat.All.of.All_Nat_induction with
    | hbase => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    | hind a ih => rw [Nat.succ_mul, Nat.add_mul, ih, Nat.succ_mul]
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  mul_comm a b := by
    induction a using _root_.Nat.All.of.All_Nat_induction with
    | hbase =>
      rw [Nat.zero_mul]
      induction b using _root_.Nat.All.of.All_Nat_induction with
      | hbase => exact (Nat.zero_mul _).symm
      | hind b ih => rw [Nat.succ_mul, ← ih, add_zero]
    | hind a ih => rw [Nat.succ_mul, ih, ← Nat.one_add, Nat.mul_add, Nat.mul_one, add_comm]

end Chapter2
