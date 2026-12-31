import Lemma.Nat.ToNatSub_Neg.eq.Add_1
import Lemma.Tensor.Permute.eq.Ite
import Lemma.Tensor.SEqPermuteTail_1
open Bool Int List Nat Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Permute__Neg.as.PermuteTail.of.Val.eq.SubLength_1)
- [cast](?lemma=Tensor.Permute__Neg.eq.Cast_PermuteTail.of.Val.eq.SubLength_1)
-/
@[path, cast]
private lemma main
  {s : List ℕ}
  {i : Fin s.length}
-- given
  (h : i.val = s.length - 1)
  (X : Tensor α s)
  (d : ℕ) :
-- imply
  X.permute i (-d) ≃ X.permuteTail (d + 1) := by
-- proof
  rw [@Tensor.Permute.eq.Ite]
  have h_toNat := ToNatSub_Neg.eq.Add_1 d
  simp
  split_ifs with h_d0 h_pos h_pos
  ·
    subst h_d0
    simp
    apply SEqCast.of.SEq.Eq
    ·
      rw [EqPermute]
    ·
      apply SEq.symm
      apply SEqPermuteTail_1
  ·
    omega
  ·
    omega
  ·
    apply SEqCast.of.SEq.Eq <;>
      rw [h_toNat]
    rw [Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1 h]

@[path, cast]
private lemma ndarray
  {s : List ℕ}
  {i : Fin s.length}
-- given
  (h : i.val = s.length - 1)
  (X : NDArray α s)
  (d : ℕ) :
-- imply
  X.permute i (-d) ≃ X.permuteTail (d + 1) := by
-- proof
  rw [@Tensor.Permute.eq.Ite.ndarray]
  have h_toNat := ToNatSub_Neg.eq.Add_1 d
  simp
  split_ifs with h_d0 h_pos h_pos
  ·
    subst h_d0
    simp
    apply SEqCast.of.SEq.Eq
    ·
      rw [EqPermute]
    ·
      apply SEq.symm
      apply SEqPermuteTail_1.ndarray
  ·
    omega
  ·
    omega
  ·
    apply SEqCast.of.SEq.Eq <;>
      rw [h_toNat]
    rw [Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1 h]


-- created on 2025-12-02
-- updated on 2026-12-20
