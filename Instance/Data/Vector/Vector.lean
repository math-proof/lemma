module

public import Theorem.Data.Vector.Basic
public import Lemma.Vector.Zero.eq.Replicate
public import Lemma.Vector.Eq_ReplicateVector__1
public import Lemma.Vector.Add.eq.Map₂
public import Lemma.Vector.Mul.eq.Map₂
public import Lemma.Vector.GetDiv.eq.DivGetS
public import Lemma.Vector.GetMul.eq.MulGetS
public import Lemma.Vector.GetAdd.eq.AddGetS
public import Lemma.Vector.GetInv.eq.InvGet
public import Lemma.Vector.GetNeg.eq.NegGet
public import Theorem.Vector.NeReplicateS.of.Ne.Gt_0
public import Lemma.List.EqGet__1
public import Lemma.Vector.EqGet0_0

@[expose] public section

open Vector


namespace List.Vector

instance [AddSemigroup α] : AddSemigroup (Vector α n) where
  add_assoc a b c := by
    simp [Add.eq.Map₂]
    ext i
    simp [get_map₂]
    apply AddSemigroup.add_assoc

instance [AddZeroClass α]  : AddZeroClass (Vector α n) where
  zero_add a := by
    rw [Add.eq.Map₂]
    ext i
    simp [Zero.eq.Replicate]
  add_zero a := by
    rw [Add.eq.Map₂]
    ext i
    simp [Zero.eq.Replicate]

instance [MulZeroClass α] : MulZeroClass (Vector α n) where
  zero_mul a := by
    rw [Mul.eq.Map₂]
    ext i
    simp [Zero.eq.Replicate]
  mul_zero a := by
    rw [Mul.eq.Map₂]
    ext i
    simp [Zero.eq.Replicate]

instance [NegZeroClass α] : NegZeroClass (Vector α n) where
  neg_zero := by
    ext i
    rw [GetNeg.eq.NegGet.fin]
    rw [EqGet0_0.fin]
    apply NegZeroClass.neg_zero

instance [AddCommMagma α] : AddCommMagma (Vector α n) where
  add_comm a b := by
    simp [Add.eq.Map₂]
    ext i
    simp [AddCommMagma.add_comm]

instance [AddMonoid α] : AddMonoid (Vector α n) where
  zero_add
  add_zero
  nsmul n v := v.map (n • ·)
  nsmul_zero x := by
    ext i
    simp only [HSMul.hSMul, SMul.smul]
    simp [Zero.eq.Replicate]
  nsmul_succ n x := by
    ext i
    simp only [HSMul.hSMul, SMul.smul]
    simp [Add.eq.Map₂]
    apply AddMonoid.nsmul_succ

instance [AddCommSemigroup α] : AddCommSemigroup (Vector α n) where
  add_comm

instance [AddCommMonoid α] : AddCommMonoid (Vector α n) where
  nsmul := NSMul.nsmul
  nsmul_zero := AddMonoid.nsmul_zero
  nsmul_succ := AddMonoid.nsmul_succ
  zero_add
  add_zero
  add_comm

instance [Mul α] [Add α] [LeftDistribClass α]: LeftDistribClass (Vector α n) where
  left_distrib a b c := by
    ext i
    simp [GetAdd.eq.AddGetS.fin]
    simp [GetMul.eq.MulGetS.fin]
    rw [GetAdd.eq.AddGetS.fin]
    apply LeftDistribClass.left_distrib

instance [Mul α] [Add α] [RightDistribClass α]: RightDistribClass (Vector α n) where
  right_distrib a b c := by
    ext i
    simp [GetAdd.eq.AddGetS.fin]
    simp [GetMul.eq.MulGetS.fin]
    rw [GetAdd.eq.AddGetS.fin]
    apply RightDistribClass.right_distrib

instance [Distrib α] : Distrib (Vector α n) where
  left_distrib
  right_distrib

instance [NonUnitalNonAssocSemiring α] : NonUnitalNonAssocSemiring (Vector α n) where
  zero_mul
  mul_zero
  left_distrib
  right_distrib

instance [Semigroup α] : Semigroup (Vector α n) where
  mul_assoc a b c := by
    ext i
    simp [GetMul.eq.MulGetS.fin]
    apply Semigroup.mul_assoc

instance [SemigroupWithZero α] : SemigroupWithZero (Vector α n) where
  zero_mul
  mul_zero

instance [NonUnitalSemiring α] : NonUnitalSemiring (Vector α n) where
  mul_assoc

instance [MulOneClass α] : MulOneClass (Vector α n) where
  one_mul a := by
    rw [Mul.eq.Map₂]
    ext i
    simp [_root_.Vector.Eq_ReplicateVector__1]
  mul_one a := by
    rw [Mul.eq.Map₂]
    ext i
    simp [_root_.Vector.Eq_ReplicateVector__1]

instance [MulZeroOneClass α] : MulZeroOneClass (Vector α n) where
  one_mul
  mul_one
  zero_mul
  mul_zero

instance [AddMonoidWithOne α] : AddMonoidWithOne (Vector α n) where
  natCast_zero := by
    simp [NatCast.natCast]
    rfl
  natCast_succ a := by
    simp [NatCast.natCast]
    ext i
    rw [GetAdd.eq.AddGetS.fin]
    rw [_root_.List.EqGet__1.fin]
    simp [get_replicate]

instance [AddCommMonoidWithOne α] : AddCommMonoidWithOne (Vector α n) where
  add_comm

instance [NonAssocSemiring α] : NonAssocSemiring (Vector α n) where
  one_mul
  mul_one
  zero_mul
  mul_zero
  left_distrib
  right_distrib
  natCast_zero := AddMonoidWithOne.natCast_zero
  natCast_succ := AddMonoidWithOne.natCast_succ

instance [MonoidWithZero α] : MonoidWithZero (Vector α n) where
  one_mul
  mul_one
  zero_mul
  mul_zero

instance [Semiring α] : Semiring (Vector α n) where
  one_mul
  mul_one
  natCast_zero := AddMonoidWithOne.natCast_zero
  natCast_succ := AddMonoidWithOne.natCast_succ

instance [Monoid α] : Monoid (Vector α n) where
  one_mul
  mul_one

instance [SubNegMonoid α] : SubNegMonoid (Vector α n) where
  zsmul n v := v.map (n • ·)
  zsmul_zero' x := by
    ext i
    simp only [HSMul.hSMul, SMul.smul]
    simp [Zero.eq.Replicate]
  zsmul_succ' n x := by
    ext i
    simp only [HSMul.hSMul, SMul.smul]
    convert SubNegMonoid.zsmul_succ' n (x.get i) using 1
    ·
      simp [get_map]
    ·
      simp [Add.eq.Map₂, get_map₂]
  zsmul_neg' n x := by
    ext i
    simp only [HSMul.hSMul, SMul.smul]
    rw [GetNeg.eq.NegGet.fin]
    simp
    congr 1
    rw [← Nat.cast_add_one]
    exact (natCast_zsmul (x.get i) (n + 1)).symm

instance [AddGroup α] : AddGroup (Vector α n) where
  neg_add_cancel x := by
    ext i
    simp [GetAdd.eq.AddGetS.fin]
    simp [GetNeg.eq.NegGet.fin]
    simp [EqGet0_0.fin]

instance [DivInvMonoid α] : DivInvMonoid (Vector α n) where
  div_eq_mul_inv a b := by
    ext i
    rw [GetDiv.eq.DivGetS.fin]
    rw [GetMul.eq.MulGetS.fin]
    rw [GetInv.eq.InvGet.fin]
    rw [DivInvMonoid.div_eq_mul_inv]

instance [NeZero n] [Nontrivial α] : Nontrivial (Vector α n) where
  exists_pair_ne := by
    let ⟨x, y, h_eq⟩ := Nontrivial.exists_pair_ne (α := α)
    use List.Vector.replicate n x, List.Vector.replicate n y
    apply NeReplicateS.of.Ne.Gt_0 (NeZero.pos n) h_eq

instance [CommMagma α] : CommMagma (Vector α n) where
  mul_comm a b := by
    simp [Mul.eq.Map₂]
    ext i
    simp [CommMagma.mul_comm]

instance [CommSemigroup α] : CommSemigroup (Vector α n) where
  mul_assoc := mul_assoc
  mul_comm := mul_comm

instance [CommMonoid α] : CommMonoid (Vector α n) where
  mul_comm := mul_comm

instance [CommSemiring α] : CommSemiring (Vector α n) where
  mul_comm := mul_comm

instance [AddCommGroup α] : AddCommGroup (Vector α n) where
  add_comm := add_comm

instance [AddGroupWithOne α] : AddGroupWithOne (Vector α n) where

instance [Ring α] : Ring (Vector α n) where

instance [CommRing α] : CommRing (Vector α n) where
  mul_comm := mul_comm

instance [Add α] [IsLeftCancelAdd α] : IsLeftCancelAdd (Vector α n) where
  add_left_cancel a := by
    unfold IsAddLeftRegular Function.Injective
    intro a₁ a₂ h
    simp at h
    ext i
    have h := congrArg (·.get i) h
    simp [GetAdd.eq.AddGetS.fin] at h
    assumption

instance [AddLeftCancelSemigroup α] : AddLeftCancelSemigroup (Vector α n) where
  add_left_cancel := IsLeftCancelAdd.add_left_cancel

instance [AddLeftCancelMonoid α] : AddLeftCancelMonoid (Vector α n) where
  add_left_cancel := IsLeftCancelAdd.add_left_cancel

instance [AddCancelCommMonoid α] : AddCancelCommMonoid (Vector α n) where
  add_left_cancel := IsLeftCancelAdd.add_left_cancel

end List.Vector
