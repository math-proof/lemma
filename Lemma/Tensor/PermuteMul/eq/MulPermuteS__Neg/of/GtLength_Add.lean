import Lemma.Bool.SEq.is.EqCast.of.Eq
import Lemma.List.Rotate_SubLength_1.eq.Cons_DropLast.of.GtLength_0
import Lemma.Tensor.Cast_Mul.eq.MulCastS.of.Eq
import Lemma.Tensor.GetMul.eq.MulGetS.of.GtGet_0.GtLength_0
import Lemma.Tensor.GetPermute__Neg.as.Permute__Neg_Get.of.GtGet_0.LtAdd_1Length
import Lemma.Tensor.PermuteTailMul.eq.MulPermuteTailS
import Lemma.Tensor.SEqMulS.of.SEq.SEq
import Lemma.Tensor.SEqPermuteS.of.SEq.Eq.Eq.GtLength
open Bool List Nat Tensor Vector Fin
set_option maxHeartbeats 250000


@[path]
private lemma main
  [Mul α]
-- given
  (h_i : s.length > i + d)
  (A B : Tensor α s) :
-- imply
  (A * B).permute ⟨i + d, h_i⟩ (-d) = A.permute ⟨i + d, h_i⟩ (-d) * B.permute ⟨i + d, h_i⟩ (-d) := by
-- proof
  induction i generalizing s A B d with
  | zero =>
    have h_toNat := ToNatSub_Neg.eq.Add_1 d
    rw [@Tensor.Permute.eq.Ite]
    simp
    have h_min : (d + 1) ⊓ s.length - 1 = d := by omega
    split_ifs with h_d h_d_neg h_d_end
    ·
      subst h_d
      have h_all := SEqPermute (i := ⟨0, h_i⟩) (s := s) (α := α)
      have h_A := h_all A
      have h_B := h_all B
      have h_A_mul_B := SEqMulS.of.SEq.SEq h_A h_B
      apply Eq.of.SEq
      symm
      apply h_A_mul_B.trans
      have h_s := Eq_Permute ⟨0, h_i⟩
      erw [@Tensor.Cast_Mul.eq.MulCastS.of.Eq (h := h_s)]
      apply SEq.of.EqCast.Eq (h := h_s)
      rw [@Tensor.Cast_Mul.eq.MulCastS.of.Eq (h := h_s)]
    ·
      omega
    ·
      simp [@Tensor.Permute.eq.Ite]
      split_ifs
      have h_permute : s.take (s.length - (1 - -(d : ℤ)).toNat) ++ (s.drop (s.length - (1 - -(d : ℤ)).toNat)).rotate ((1 - -(d : ℤ)).toNat ⊓ s.length - 1) = s.permute ⟨0 + d, h_i⟩ (-(d : ℤ)) := by
        simp only [h_toNat]
        simp [h_min]
        rw [Permute__Neg.eq.Cons_EraseIdx]
        simp [show (s.length - (d + 1)) = 0 by omega]
        simp [h_d_end]
        apply Rotate_SubLength_1.eq.Cons_DropLast.of.GtLength_0
        omega
      rw [MulCastS.eq.Cast_Mul.of.Eq h_permute]
      apply Cast.of.SEq.Eq h_permute
      rw [PermuteTailMul.eq.MulPermuteTailS]
    ·
      simp [@Tensor.Permute.eq.Ite]
      split_ifs
      apply Eq.of.EqDataS
      simp [DataMul.eq.MulDataS]
      apply EqCast.of.SEq.Eq
      ·
        simp only [h_toNat]
        simp [Permute__Neg.eq.Append_AppendRotateDropTake, h_min]
      ·
        rw [SplitAtMul.eq.MulSplitAtS]
        rw [TensorMul.eq.MulTensorS]
        rw [PermuteTailMul.eq.MulPermuteTailS]
        rw [DataMul.eq.MulDataS]
        rw [FlattenMul.eq.MulFlattenS]
        apply SEq.of.All_EqGetS.Eq.fin
        ·
          intro t
          have h_t := t.isLt
          simp [@Vector.GetMul.eq.MulGetS.fin]
          repeat rw [GetCast.eq.Get.of.Eq.fin]
          repeat {
            simp only [h_toNat]
            simp [Permute__Neg.eq.Append_AppendRotateDropTake, h_min]
          }
        ·
          simp only [h_toNat]
          simp [Permute__Neg.eq.Append_AppendRotateDropTake, h_min]
  | succ i ih =>
    apply Eq.of.All_EqGetS.GtLength_0 (h := by simp; omega)
    intro t
    have h_t := t.isLt
    rw [GetMul.eq.MulGetS.of.GtGet_0.GtLength_0.fin _ h_t]
    simp [GetPermute__Neg.eq.Get_0.of.Gt (by simp) (d := d) (s := s) (i := ⟨i + 1 + d, h_i⟩)] at h_t
    have h_all := GetPermute__Neg.as.Permute__Neg_Get.of.GtGet_0.LtAdd_1Length (s := s) (i := i + d) (k := t) (by grind) h_t (d := d) (α := α) (by grind)
    have h_A := h_all A
    have := SEqPermuteS.of.SEq.Eq.Eq.GtLength (s := s) (i := i + d + 1) (i' := i + 1 + d) (d := -d) (d' := -d) (by omega) (by omega) (by omega) (by rfl) (A := A)
    have := SEqGetS.of.SEq.GtLength.fin (i := t) (by rwa [LengthPermute__Neg.eq.Get_0.of.Gt (by simp)]) this
    have h_A := this.symm.trans h_A
    have h_B := h_all B
    have := SEqPermuteS.of.SEq.Eq.Eq.GtLength (s := s) (i := i + d + 1) (i' := i + 1 + d) (d := -d) (d' := -d) (by omega) (by omega) (by omega) (by rfl) (A := B)
    have := SEqGetS.of.SEq.GtLength.fin (i := t) (by rwa [LengthPermute__Neg.eq.Get_0.of.Gt (by simp)]) this
    have h_B := this.symm.trans h_B
    have h_A_mul_B := SEqMulS.of.SEq.SEq h_A h_B
    apply Eq.of.SEq
    symm
    apply h_A_mul_B.trans
    rw [← ih (s := s.tail) (by grind) (A.get ⟨t, by grind⟩) (B.get ⟨t, by grind⟩) (d := d)]
    have h_AB := h_all (A * B)
    simp [GetMul.eq.MulGetS.of.GtGet_0.GtLength_0.fin _ h_t] at h_AB
    have := SEqPermuteS.of.SEq.Eq.Eq.GtLength (s := s) (i := i + d + 1) (i' := i + 1 + d) (d := -d) (d' := -d) (by omega) (by omega) (by omega) (by rfl) (A := A * B)
    have := SEqGetS.of.SEq.GtLength.fin (i := t) (by rwa [LengthPermute__Neg.eq.Get_0.of.Gt (by simp)]) this
    exact (this.symm.trans h_AB).symm

@[path]
private lemma ndarray
  [Mul α]
-- given
  (h_i : s.length > i + d)
  (A B : NDArray α s) :
-- imply
  (A * B).permute ⟨i + d, h_i⟩ (-d) = A.permute ⟨i + d, h_i⟩ (-d) * B.permute ⟨i + d, h_i⟩ (-d) := by
-- proof
  simp_rw [@Permute.eq.Ite.ndarray]
  simp
  split_ifs with h_d h_d_neg h_d_end
  ·
    exact Cast_Mul.eq.MulCastS.of.Eq.ndarray (s' := s.permute ⟨i + d, h_i⟩ (-d)) (by simp [h_d, EqPermute]) A B
  ·
    omega
  ·
    omega
  ·
    rename_i h_end
    rw [PermuteTailMul.eq.MulPermuteTailS.ndarray]
    symm
    apply MulCastS.eq.Cast_Mul.of.Eq.ndarray
    rw [Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1 h_end d]
    have h_toNat : (1 + (d : ℤ)).toNat = d + 1 := by omega
    simp [h_toNat]
  ·
    let k := i + d + 1
    let r := (1 - -(d : ℤ)).toNat
    let YA : NDArray (Fin (s.drop k).prod → α) (s.take k) := ⟨Function.splitAt A.data k⟩
    let YB : NDArray (Fin (s.drop k).prod → α) (s.take k) := ⟨Function.splitAt B.data k⟩
    let YAB : NDArray (Fin (s.drop k).prod → α) (s.take k) := ⟨Function.splitAt (A * B).data k⟩
    have hY : YAB = YA * YB := rfl
    have hcast {m n : ℕ} (h : m = n) (a b : Fin m → α) :
      cast (congrArg (fun q => Fin q → α) h) (a * b) =
        cast (congrArg (fun q => Fin q → α) h) a *
        cast (congrArg (fun q => Fin q → α) h) b := by
      cases h
      rfl
    have hflatten {m n : ℕ} (a b : Fin m → Fin n → α) :
      Function.flatten (fun j => a j * b j) = Function.flatten a * Function.flatten b := by
      funext q
      rfl
    apply congrArg NDArray.mk
    change cast _ (Function.flatten (YAB.permuteTail r).data) =
      (cast _ (Function.flatten (YA.permuteTail r).data) : Fin (s.permute ⟨i + d, h_i⟩ (-(d : ℤ))).prod → α) *
      (cast _ (Function.flatten (YB.permuteTail r).data) : Fin (s.permute ⟨i + d, h_i⟩ (-(d : ℤ))).prod → α)
    rw [hY, PermuteTailMul.eq.MulPermuteTailS.ndarray]
    change cast _ (Function.flatten (fun j => (YA.permuteTail r).data j * (YB.permuteTail r).data j)) =
      (cast _ (Function.flatten (YA.permuteTail r).data) : Fin (s.permute ⟨i + d, h_i⟩ (-(d : ℤ))).prod → α) *
      (cast _ (Function.flatten (YB.permuteTail r).data) : Fin (s.permute ⟨i + d, h_i⟩ (-(d : ℤ))).prod → α)
    rw [hflatten (YA.permuteTail r).data (YB.permuteTail r).data]
    apply hcast
    dsimp [k, r]
    have h_toNat : (1 - -(d : ℤ)).toNat = d + 1 := by omega
    simp only [h_toNat]
    exact (ProdPermute__Neg.eq.MulProd_ProdDrop ⟨i + d, h_i⟩ d).symm


-- created on 2025-12-02
-- updated on 2026-12-23
