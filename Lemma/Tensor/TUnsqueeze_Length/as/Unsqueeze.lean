import Lemma.List.InsertIdxCons.eq.Cons_InsertIdx.of.Gt_0
import Lemma.List.PermuteCons.eq.Cons_Permute.Ge
import Lemma.List.PermuteInsertIdx_Length.eq.InsertIdx_SubLength_1.GtLength_0
import Lemma.List.Permute.eq.Swap_Sub_1.GtVal_0
import Lemma.List.ProdDropCons_Append.eq.MulGet_SubLength_1.GtLength_0
import Lemma.List.ProdPermute.eq.Prod
import Lemma.List.ProdRotate.eq.MulProdS
import Lemma.Tensor.DataUnsqueeze.as.Data
import Lemma.Tensor.T.as.Permute__Neg1.of.GtLength_0
open Bool Fin List Nat Tensor Vector Set


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (X : Tensor α s) :
-- imply
  (X.unsqueeze s.length)ᵀ ≃ X.unsqueeze (s.length - 1) := by
-- proof
  match s with
  | [] =>
    unfold Tensor.T
    unfold Tensor.transpose
    simp
    apply SEqCast.of.Eq
    simp
  | n :: s =>
    rw [T.eq.Cast_Permute__Neg1.of.GtLength_0 (by simp)]
    simp
    apply SEqCast.of.SEq.Eq
    ·
      simp
      rw [Swap.eq.Permute__Neg1.of.GtLength (by simp)]
      congr 1
      ·
        simp
      ·
        grind
    ·
      erw [@Tensor.Permute.eq.Ite]
      simp
      have h_s := Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1
        (s := n :: s.insertIdx s.length 1)
        (i := ⟨(s.insertIdx s.length 1).length, by grind⟩)
        (by grind) 1
      apply SEqCast.of.SEq.Eq (by aesop)
      unfold permuteTail
      simp
      simp only [LengthCons.eq.AddLength_1] at h_s
      apply SEq.of.SEqDataS.Eq
      ·
        rw [← h_s]
        simp
        if h_s : s = [] then
          subst h_s
          simp
          rw [Permute.eq.Swap_Sub_1.GtVal_0 (by grind)]
          simp
        else
          have := PermuteCons.eq.Cons_Permute.Ge
            (s := s.insertIdx s.length 1)
            (i := ⟨s.length, by grind⟩)
            (d := 1)
            (by grind)
            n
          simp at this
          rw [this]
          rw [InsertIdxCons.eq.Cons_InsertIdx.of.Gt_0 (by grind)]
          congr 1
          apply PermuteInsertIdx_Length.eq.InsertIdx_SubLength_1.GtLength_0
          grind
      ·
        simp
        apply SEqCast.of.SEq.Eq (by simp)
        have := DataUnsqueeze.as.Data X s.length
        symm
        apply this.trans
        apply SEq.of.All_EqGetS.Eq.fin (by simp [ProdRotate.eq.Prod])
        intro t
        have h_t := t.isLt
        have h_s := congrArg List.prod h_s
        rw [ProdAppend.eq.MulProdS, ProdPermute.eq.Prod, ProdCons.eq.Mul_Prod, ProdInsertIdx.eq.Prod, ← ProdCons.eq.Mul_Prod] at h_s
        conv_rhs at h_t => rw [h_s]
        let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
        let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
        rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
        simp
        unfold Tensor.rotate
        simp
        have h_r := r.isLt
        simp only [ProdRotate.eq.MulProdS] at h_r
        rw [GetCast.eq.Get.of.Eq.fin]
        ·
          let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_r
          let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
          rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
          rw [@Vector.GetTranspose.eq.Get.fin]
          repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          simp [show 1 % (s.length + 1 + 1 - s.length) = 1 by grind]
          simp [Unsqueeze.eq.TensorCast_Data]
          erw [GetCast.eq.Get.of.Eq.fin (by simp)]
          congr 1
          simp
          apply Eq_Fin.of.EqVal
          if h_s : s = [] then
            subst h_s
            have h_q' := q'.isLt
            simp at h_q' h_qr h_q'r' ⊢
            rw [h_q'] at h_q'r' ⊢
            simp at h_q'r' ⊢
            rwa [← h_q'r']
          else
            have h_q' := q'.isLt
            simp [InsertIdx_Length.eq.Append_List s 1] at h_q'
            conv_rhs at h_q' => rw [EqMod.of.Lt (by grind)]
            simp at h_q'
            simp [h_q']
            simp [ProdRotate.eq.Prod] at h_qr
            simp [ProdDropCons_Append.eq.MulGet_SubLength_1.GtLength_0 (show s.length > 0 by grind) n 1] at h_qr ⊢
            have h_r : r = (r' : ℕ) := by simpa [h_q', Nat.mul_zero, Nat.zero_add] using h_q'r'
            simpa [← h_r]
        ·
          simp only [ProdRotate.eq.MulProdS]

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (X : NDArray α s) :
-- imply
  (X.unsqueeze s.length).T ≃ X.unsqueeze (s.length - 1) := by
-- proof
  match s with
  | [] =>
    unfold NDArray.T
    unfold NDArray.transpose
    simp
    apply SEqCast.of.Eq
    simp
  | n :: s =>
    rw [T.eq.Cast_Permute__Neg1.of.GtLength_0.ndarray (by simp)]
    simp
    apply SEqCast.of.SEq.Eq
    ·
      simp
      rw [Swap.eq.Permute__Neg1.of.GtLength (by simp)]
      congr 1
      ·
        simp
      ·
        grind
    ·
      erw [@Tensor.Permute.eq.Ite.ndarray]
      simp
      have h_s := Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1
        (s := n :: s.insertIdx s.length 1)
        (i := ⟨(s.insertIdx s.length 1).length, by grind⟩)
        (by grind) 1
      apply SEqCast.of.SEq.Eq (by aesop)
      unfold NDArray.permuteTail
      simp
      simp only [LengthCons.eq.AddLength_1] at h_s
      apply SEq.of.SEqDataS.Eq.ndarray
      ·
        rw [← h_s]
        simp
        if h_s : s = [] then
          subst h_s
          simp
          rw [Permute.eq.Swap_Sub_1.GtVal_0 (by grind)]
          simp
        else
          have := PermuteCons.eq.Cons_Permute.Ge
            (s := s.insertIdx s.length 1)
            (i := ⟨s.length, by grind⟩)
            (d := 1)
            (by grind)
            n
          simp at this
          rw [this]
          rw [InsertIdxCons.eq.Cons_InsertIdx.of.Gt_0 (by grind)]
          congr 1
          apply PermuteInsertIdx_Length.eq.InsertIdx_SubLength_1.GtLength_0
          grind
      ·
        simp
        apply SEqCast.of.SEq.Eq (by simp)
        have h_data : SEq (Vector := fun k => Fin k → α)
            (X.unsqueeze s.length).data X.data := DataUnsqueeze.as.Data.ndarray X s.length
        symm
        apply h_data.trans
        apply SEq.of.All_EqGetS.Eq.fun (by simp [ProdRotate.eq.Prod])
        intro t
        have h_t := t.isLt
        have h_s := congrArg List.prod h_s
        rw [ProdAppend.eq.MulProdS, ProdPermute.eq.Prod, ProdCons.eq.Mul_Prod, ProdInsertIdx.eq.Prod, ← ProdCons.eq.Mul_Prod] at h_s
        conv_rhs at h_t => rw [h_s]
        let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
        let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
        simp only [GetElem.getElem]
        let tv := t.val
        change X.data[t] = (Function.flatten _)[tv]
        rw [GetFlatten.eq.Get.of.Eq_AddMul.fun h_qr]
        simp
        unfold NDArray.rotate
        dsimp only
        simp
        have h_r := r.isLt
        simp only [ProdRotate.eq.MulProdS] at h_r
        simp only [Function.map]
        rw [GetCast.eq.Get.of.Eq.fun]
        ·
          let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_r
          let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
          simp only [GetElem.getElem]
          let rv := r.val
          change X.data[t] = (Function.flatten _)[rv]
          rw [GetFlatten.eq.Get.of.Eq_AddMul.fun h_q'r']
          change X.data[t] = (Function.splitAt _ _)[r'][q']
          repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fun]
          simp [show 1 % (s.length + 1 + 1 - s.length) = 1 by grind]
          simp [Unsqueeze.eq.TensorCast_Data.ndarray]
          simp only [Function.splitAt]
          erw [GetCast.eq.Get.of.Eq.fun (by simp)]
          apply congrArg X.data
          simp
          apply Eq_Fin.of.EqVal
          if h_s : s = [] then
            subst h_s
            have h_q' := q'.isLt
            simp at h_q' h_qr h_q'r' ⊢
            rw [h_q'] at h_q'r' ⊢
            simp at h_q'r' ⊢
            rw [← h_q'r']
            simpa [Nat.add_comm, Nat.mul_comm] using h_qr
          else
            have h_q' := q'.isLt
            simp [InsertIdx_Length.eq.Append_List s 1] at h_q'
            conv_rhs at h_q' => rw [EqMod.of.Lt (by grind)]
            simp at h_q'
            simp [h_q']
            simp [ProdRotate.eq.Prod] at h_qr
            simp [ProdDropCons_Append.eq.MulGet_SubLength_1.GtLength_0 (show s.length > 0 by grind) n 1] at h_qr ⊢
            have h_r : r = (r' : ℕ) := by simpa [h_q', Nat.mul_zero, Nat.zero_add] using h_q'r'
            rw [← h_r]
            simpa [Nat.add_comm, Nat.mul_comm] using h_qr
        ·
          simp only [ProdRotate.eq.MulProdS]


-- created on 2026-07-11
-- updated on 2026-12-23
