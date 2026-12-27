import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.List.Drop.eq.AppendTakeDrop
import Lemma.List.DropPermute__Neg.eq.Drop
import Lemma.List.EqPermutePermute__Neg.of.In_Ioo_Length
import Lemma.List.Permute__Neg.eq.Append_RotateDropTake.of.EqLength_Add_1
import Lemma.List.ProdDrop.eq.Get.of.EqLength_Add_1
import Lemma.List.ProdDropPermute__Neg.eq.ProdDrop.of.Add.eq.SubLength_1
import Lemma.List.ProdPermute.eq.Prod
import Lemma.List.TailTakeDrop.eq.TakeDrop
import Lemma.Fin.Any_Eq_AddMul.Lt_Mul
import Lemma.Nat.AddMul.lt.Mul.of.Lt.Lt
import Lemma.Nat.Div.eq.Zero.of.Lt
import Lemma.Nat.DivAddMul.eq.Add_Div.of.Gt_0
import Lemma.Nat.EqMin.of.Ge
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Nat.ToNatSub_Neg.eq.Add_1
import Lemma.Tensor.Permute.eq.Ite
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Tensor.DataCast.as.Data.of.Eq
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.GetTranspose.eq.Get
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Nat List Bool Tensor Vector Fin Set
set_option maxHeartbeats 800000


@[path]
private lemma main
  [NeZero d]
  [NeZero i]
  {s : List ℕ}
-- given
  (h : i + d = s.length - 1)
  (X : Tensor α s) :
-- imply
  have := NeZero.pos d
  (X.permute ⟨i + d, by rw [h]; have := NeZero.pos d; omega⟩ (-d)).permute ⟨i, by simp; omega⟩ d ≃ X := by
-- proof
  intro h_d
  have h_i_eq : i = s.length - (d + 1) := by omega
  rw [@Tensor.Permute.eq.Ite (i := ⟨i, by simp; omega⟩) (d := d)]
  simp
  have h_i := NeZero.pos i
  split_ifs
  repeat omega
  have h_permute := EqPermutePermute__Neg.of.In_Ioo_Length (s := s) (i := i + d) (j := i) ⟨by omega, by omega⟩
  simp at h_permute
  rw [EqSubAdd.left] at h_permute
  apply SEq.of.SEqDataS.Eq h_permute
  apply SEqCast.of.SEq.Eq
  ·
    rw [MulProdS.eq.ProdAppend]
    rw [Permute.eq.Append_AppendRotateTakeDrop]
  ·
    apply SEq.of.All_EqGetS.Eq
    ·
      intro t
      have h_t := t.isLt
      let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
      simp [GetFlatten.eq.Get.of.Eq_AddMul h_qr]
      unfold Tensor.permuteHead
      have h_r := r.isLt
      simp only [ProdAppend.eq.MulProdS] at h_r
      simp [GetElem.getElem]
      rw [GetCast.eq.Get.of.Eq.fin]
      ·
        let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_r
        let ⟨h_q'_div, _⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
        rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
        unfold Tensor.rotate
        have h_q' := q'.isLt
        have h_r' := r'.isLt
        simp at h_r'
        simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_q'
        repeat rw [GetCast.eq.Get.of.Eq.fin]
        ·
          let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_q'
          have h_qₐ := qₐ.isLt
          have h_rₐ := rₐ.isLt
          simp at h_qₐ h_rₐ
          have h_1_lt_d1 : 1 < d + 1 := by omega
          rw [EqMin.of.Le (by omega), EqMod.of.Lt h_1_lt_d1] at h_qₐ h_rₐ
          rw [DropTakeDrop.eq.DropTake] at h_qₐ
          have h_length_eq_add_1 : s.length = i + d + 1 := by omega
          have h_take_all : (s.permute ⟨i + d, by omega⟩ (-d)).take (d + i + 1) = s.permute ⟨i + d, by omega⟩ (-d) :=
            EqTake.of.LeLength (by simp [List.length_permute]; omega)
          rw [h_take_all] at h_qₐ
          rw [DropPermute__Neg.eq.TakeDrop.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) (by omega)] at h_qₐ
          rw [TakeTake.eq.Take.of.Gt (show d + 1 > 1 by omega)] at h_rₐ
          let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
          rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₐrₐ]
          rw [GetTranspose.eq.Get.fin]
          repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          rw [@Tensor.Permute.eq.Ite (i := ⟨i + d, by omega⟩) (d := -d)]
          simp
          split_ifs
          repeat omega
          have h_toNat := ToNatSub_Neg.eq.Add_1 d
          unfold Tensor.permuteTail
          simp
          rw [DataCast.eq.Cast_Data.of.Eq]
          ·
            simp
            rw [Add_Add.eq.AddAdd (a := i), ← h_length_eq_add_1] at h_r'
            rw [Drop.eq.Nil.of.LeLength (i := s.length) (by simp)] at h_r'
            simp at h_r'
            simp [h_r']
            have h_Ltqₐrₐ : rₐ * ((s.drop i).take d).prod + qₐ < ((s.permute ⟨i + d, by grind⟩ (-d)).drop i).prod := by
              rw [Prod.eq.MulProdS ((s.permute ⟨i + d, by grind⟩ (-d)).drop i) 1]
              simp
              rw [DropPermute__Neg.eq.TakeDrop.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) (by omega)]
              apply AddMul.lt.Mul.of.Lt.Lt h_rₐ h_qₐ
            have h_lt : q * ((s.permute ⟨i + d, by grind⟩ (-(d : ℤ))).drop i).prod + (rₐ * ((((s.permute ⟨i + d, by grind⟩ (-(d : ℤ))).drop i).take (d + 1)).drop (1 % ((d + 1) ⊓ (s.length - i)))).prod + qₐ) * ((s.permute ⟨i + d, by grind⟩ (-(d : ℤ))).drop (i + (d + 1))).prod < (s.take (s.length - (1 - -(d : ℤ)).toNat)).prod * ((s.drop (s.length - (1 - -(d : ℤ)).toNat)).rotate ((1 - -(d : ℤ)).toNat ⊓ s.length - 1)).prod := by
              rw [h_toNat]
              simp [← h_i_eq]
              rw [EqMin.of.Le (by omega), EqMod.of.Lt h_1_lt_d1]
              rw [EqMin.of.Lt (by omega), EqSubAdd]
              rw [Add_Add.eq.AddAdd (a := i)]
              rw [DropPermute__Neg.eq.Drop ⟨i + d, by grind⟩]
              simp [← h_length_eq_add_1]
              simp [TailTakeDrop.eq.TakeDrop]
              rw [TakeDropPermute__Neg.eq.TakeDrop.of.GtLength_Add (by omega)]
              simp [ProdRotate.eq.Prod]
              rw [← ProdPermute.eq.Prod (s := s) ⟨i + d, by omega⟩ (-d)]
              rw [Prod.eq.MulProdS (s.permute ⟨i + d, by omega⟩ (-d)) i]
              apply AddMul.lt.Mul.of.Lt.Lt
              ·
                grind
              ·
                simpa
            rw [GetCast.eq.Get.of.Eq.fin]
            ·
              let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
              let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
              simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₑrₑ]
              unfold Tensor.rotate
              simp
              have h_rₑ := rₑ.isLt
              simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_rₑ
              rw [GetCast.eq.Get.of.Eq.fin]
              ·
                let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.Lt_Mul h_rₑ
                let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
                rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₕrₕ]
                rw [GetTranspose.eq.Get.fin]
                repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                apply congrArg
                simp only [h_toNat]
                have h_d1_le_length :  d + 1 ≤ s.length := by omega
                simp [EqMin.of.Le h_d1_le_length]
                rw [Sub_Sub.eq.Min]
                simp [EqMin.of.Ge h_d1_le_length]
                simp [← h_i_eq]
                rw [ProdDrop.eq.Get.of.EqLength_Add_1 (n := i + d) (by omega)]
                simp only [h_toNat] at h_qₑ_div
                simp [h_qₑ_div]
                repeat rw [EqMin.of.Le (by omega)]
                rw [EqSubAdd, EqMod.of.Lt (show d + 1 > 1 by omega)]
                rw [Add_Add.eq.AddAdd (a := i)]
                rw [DropPermute__Neg.eq.Drop ⟨i + d, by grind⟩]
                rw [Drop.eq.Nil.of.LeLength (i := i + d + 1) (by omega)]
                simp [← h_i_eq]
                rw [ProdRotate.eq.Prod]
                rw [TailTakeDrop.eq.TakeDrop]
                rw [TakeDropPermute__Neg.eq.TakeDrop.of.GtLength_Add (by omega)]
                simp [h_qr]
                rw [Add_Add.eq.AddAdd (a := i)]
                rw [DropPermute__Neg.eq.Drop ⟨i + d, by grind⟩]
                rw [Drop.eq.Nil.of.LeLength (i := i + d + 1) (by omega)]
                simp
                rw [ProdRotate.eq.Prod]
                simp [TakeDrop.eq.DropTake (j := d + 1)]
                rw [Add_Add.eq.AddAdd (a := i)]
                simp [← h_length_eq_add_1]
                rw [EqTake.of.LeLength (n := s.length) (by simp)]
                rw [ProdDropPermute__Neg.eq.ProdDrop.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) (by omega)]
                rw [DivAddMul.eq.Add_Div.of.Gt_0]
                ·
                  simp [MulAdd.eq.AddMulS, AddAdd.eq.Add_Add]
                  rw [ProdDropPermute__Neg.eq.ProdDrop.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) (by omega)] at h_Ltqₐrₐ
                  simp at h_Ltqₐrₐ
                  simp [Div.eq.Zero.of.Lt h_Ltqₐrₐ]
                  simp [h_q'r', h_r']
                  rw [Drop.eq.Nil.of.LeLength (i := i + (d + 1)) (by simp; omega)]
                  simp
                  simp only [h_toNat] at h_qₕ_div h_rₕ_mod
                  simp [Sub_Sub.eq.Min, EqMin.of.Ge h_d1_le_length] at h_qₕ_div h_rₕ_mod
                  simp [EqMin.of.Le h_d1_le_length] at h_qₕ_div h_rₕ_mod
                  simp [← h_i_eq] at h_qₕ_div h_rₕ_mod
                  simp [h_qₕ_div, h_rₕ_mod]
                  simp [h_qₐrₐ]
                  simp only [h_toNat, ← h_i_eq] at h_rₑ
                  simp at h_rₑ
                  simp [EqMin.of.Le h_d1_le_length] at h_rₑ
                  rw [EqMod.of.Lt (by omega), _root_.mul_comm, MulProdS.eq.ProdAppend] at h_rₑ
                  rw [AppendTakeDrop.eq.Drop] at h_rₑ
                  simp only [h_toNat, ← h_i_eq] at h_rₑ_mod
                  simp [EqMin.of.Le h_d1_le_length] at h_rₑ_mod
                  simp [ProdRotate.eq.Prod] at h_rₑ_mod
                  rw [Add_Add.eq.AddAdd (a := i)] at h_rₑ_mod
                  rw [DropPermute__Neg.eq.Drop ⟨i + d, by grind⟩] at h_rₑ_mod
                  rw [Drop.eq.Nil.of.LeLength (i := i + d + 1) (by omega)] at h_rₑ_mod
                  simp at h_rₑ_mod
                  rw [EqMin.of.Le (show d + 1 ≤ s.length - i by omega)] at h_rₑ_mod
                  rw [EqMod.of.Lt h_1_lt_d1] at h_rₑ_mod
                  simp [TakeDrop.eq.DropTake] at h_rₑ_mod
                  rw [EqTake.of.LeLength (n := i + (d + 1)) (by simp; omega)] at h_rₑ_mod
                  rw [DropPermute__Neg.eq.TakeDrop.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) (by omega)] at h_rₑ_mod
                  rw [ProdDropPermute__Neg.eq.ProdDrop.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) (by omega)] at h_rₑ_mod
                  simp at h_rₑ_mod
                  rw [EqMod.of.Lt h_Ltqₐrₐ] at h_rₑ_mod
                  simp [h_rₑ_mod]
                  rw [DivAddMul.eq.Add_Div.of.Gt_0]
                  ·
                    rw [EqMin.of.Le (by omega)]
                    rw [EqMod.of.Lt h_1_lt_d1]
                    rw [EqMod.of.Lt h_qₐ]
                    simp [Div.eq.Zero.of.Lt h_qₐ]
                    left
                    simp [TakeDrop.eq.DropTake]
                    rw [EqTake.of.LeLength (n := i + (d + 1)) (by simp; omega)]
                    simp [DropTake.eq.TakeDrop]
                    rw [ProdTakeDrop.eq.Get.of.GtLength (i := i) (s := s.permute ⟨i + d, by grind⟩ (-d)) (by simp; omega)]
                    simp [GetPermute__Neg.eq.Get_Add.of.GtLength_Add]
                  ·
                    grind
                ·
                  rw [ProdRotate.eq.Prod] at h_r
                  rw [MulProdS.eq.ProdAppend] at h_r
                  simp at h_r
                  rw [ProdDropPermute__Neg.eq.ProdDrop.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) (by omega)] at h_r
                  grind
              ·
                rw [MulProdS.eq.ProdAppend]
                rw [Rotate.eq.AppendDrop__Take]
            ·
              rw [h_toNat]
              rw [MulProdS.eq.ProdAppend]
              rw [EqMin.of.Lt (by omega), EqSubAdd]
              simp [← h_i_eq]
              rw [MulProdS.eq.ProdAppend]
              rw [Permute__Neg.eq.Append_RotateDropTake.of.EqLength_Add_1 h_length_eq_add_1]
          ·
            rw [h_toNat]
            simp [Permute__Neg.eq.Append_AppendRotateDropTake]
            rw [TakeTake.eq.Take.of.Gt (by omega)]
            simp [← h_i_eq]
            rw [EqMin.of.Lt (by omega), EqSubAdd]
            rw [EqTake.of.LeLength (by omega)]
            rw [Drop.eq.Nil.of.LeLength (i := i + d + 1) (by omega)]
            simp
        ·
          rw [MulProdS.eq.ProdAppend]
        .
          rw [Rotate.eq.AppendDrop__Take]
      ·
        rw [MulProdS.eq.ProdAppend]
    ·
      rw [MulProdS.eq.ProdAppend]
      apply congrArg
      rwa [← Permute.eq.Append_AppendRotateTakeDrop (i := ⟨i, by simp; omega⟩) (d := d)]

@[path]
private lemma ndarray
  [NeZero d]
  [NeZero i]
  {s : List ℕ}
-- given
  (h : i + d = s.length - 1)
  (X : NDArray α s) :
-- imply
  (X.permute ⟨i + d, by have := NeZero.pos i; have := NeZero.pos d; omega⟩ (-d)).permute
    ⟨i, by simp [List.length_permute]; have := NeZero.pos i; omega⟩ d ≃ X := by
-- proof
  have := NeZero.pos d
  have := NeZero.pos i
  have hlen : s.length = i + d + 1 := by omega
  let P := s.take i
  let T := s.drop i
  let R := T.rotate d
  have hPlen : P.length = i := by simp [P, hlen]; omega
  have hTlen : T.length = d + 1 := by simp [T]; omega
  have hRlen : R.length = d + 1 := by simp [R, List.length_rotate, hTlen]
  have hPT : P ++ T = s := List.take_append_drop i s
  have hshape := EqPermutePermute__Neg.of.In_Ioo_Length (s := s) (i := i + d) (j := i)
    ⟨by omega, by omega⟩
  simp at hshape
  rw [EqSubAdd.left] at hshape
  apply SEq.of.SEqDataS.Eq.ndarray hshape
  apply Vector.SEq.of.All_EqGetS.Eq.fun (h_n := congrArg List.prod hshape)
  intro t
  have hcastEval {m p : ℕ} (h : m = p) (v : Fin m → α) (j : Fin p) := by
    simpa only [GetElem.fin] using GetCast.eq.Get.of.Eq.fun h v j
  have ndCastData {q q' : List ℕ} (h : q = q') (Y : NDArray α q) (j : Fin q'.prod) :
    (cast (congrArg (NDArray α) h) Y).data j =
      Y.data (Fin.cast (congrArg List.prod h).symm j) := by
    subst h
    rfl
  have h_split_bound : ∀ {S : List ℕ} {dd : ℕ}
    (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
    ii.val * (S.drop dd).prod + jj.val < S.prod := by
    intro S dd ii jj
    rw [← List.prod_take_mul_prod_drop S dd]
    exact AddMul.lt.Mul ii jj
  have split_apply : ∀ {S : List ℕ} {dd : ℕ} (v : Fin S.prod → α)
    (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
    Function.splitAt v dd ii jj =
      v ⟨ii.val * (S.drop dd).prod + jj.val, h_split_bound ii jj⟩ := by
    intro S dd v ii jj
    exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v ii jj
  have flatten_at : ∀ {m n : ℕ} (v : Fin m → Fin n → α) (idx : Fin (m * n))
    (q : Fin m) (r : Fin n) (h : idx.val = q.val * n + r.val),
    Function.flatten v idx = v q r := by
    intro m n v idx q r h
    have h_k : idx = finProdFinEquiv (q, r) := by
      apply Fin.ext
      simp [h, Nat.mul_comm, Nat.add_comm]
    simp [h_k, Function.flatten, Equiv.symm_apply_apply]
  have hN : s.prod = P.prod * T.prod := by
    rw [← List.prod_append, hPT]
  let s1 := s.permute ⟨i + d, by have := NeZero.pos i; have := NeZero.pos d; omega⟩ (-d)
  let A : NDArray α s1 := X.permute ⟨i + d, by have := NeZero.pos i; have := NeZero.pos d; omega⟩ (-d)
  have hs1len : s1.length = s.length := by simp [s1, List.length_permute]
  have hs1eq : s1 = P ++ R := by
    simp only [s1]
    rw [Permute__Neg.eq.AppendTake__RotateDrop.of.Val.eq.SubLength_1
      (i := ⟨i + d, by omega⟩) (by omega) d]
    simp [P, T, R, hlen]
  let iFin : Fin s1.length := ⟨i, by rw [hs1len]; omega⟩
  have hBeq := Tensor.Permute.eq.Ite.ndarray A iFin d
  rw [hBeq]
  rw [dite_eq_right (by omega : (d : ℤ) ≠ 0)]
  rw [dite_eq_left (by omega : (d : ℤ) > 0)]
  have hiFin_val : iFin.val ≠ 0 := by simp [iFin]; omega
  rw [dite_eq_right hiFin_val]
  have hival : iFin.val = i := rfl
  have hs1take : s1.take iFin.val = P := by rw [hival, hs1eq]; simp [hPlen]
  have hs1drop : s1.drop iFin.val = R := by rw [hival, hs1eq]; simp [hPlen]
  have hRtake : R.take (d + 1) = R := EqTake.of.LeLength (by omega)
  have hRdrop : R.drop (d + 1) = [] := by rw [List.drop_eq_nil_iff]; omega
  have hkHead : ((d : ℤ) + 1).toNat = d + 1 := by omega
  let nRow : ℕ :=
    (((s1.drop iFin.val).take ((d : ℤ) + 1).toNat).rotate 1 ++ (s1.drop iFin.val).drop ((d : ℤ) + 1).toNat).prod
  have hRprod : R.prod = T.prod := ProdRotate.eq.Prod T d
  have hRot1prod : (R.rotate 1).prod = R.prod := ProdRotate.eq.Prod R 1
  have hnRow : nRow = T.prod := by
    dsimp only [nRow]
    rw [hkHead, hs1drop, hRtake, hRdrop]
    simp only [List.append_nil]
    rw [hRot1prod, hRprod]
  have hOuterProd : (s1.take iFin.val).prod * nRow = (s1.permute iFin d).prod := by
    have hBprod : (s1.permute iFin d).prod = s.prod := congrArg List.prod hshape
    calc
      _ = P.prod * T.prod := by rw [hs1take, hnRow]
      _ = s.prod := hN.symm
      _ = (s1.permute iFin d).prod := hBprod.symm
  have htRow : t.val < (s1.take iFin.val).prod * nRow := by
    simpa only [hOuterProd] using t.isLt
  let ⟨a, u, h_au⟩ := Any_Eq_AddMul.Lt_Mul htRow
  simp only [GetElem.getElem]
  erw [hcastEval]
  case h => exact hOuterProd
  rw [flatten_at (q := a) (r := u) (h := by simp [Fin.val_cast]; exact h_au)]
  unfold NDArray.permuteHead
  simp
  erw [hcastEval]
  case h =>
    simp only [hs1drop, hRtake, hRdrop, hRot1prod, List.prod_nil, Nat.mul_one]
    exact hRprod.trans hnRow.symm
  unfold NDArray.rotate
  simp
  have hdrop : (s1.drop ↑iFin).drop (d + 1) = [] := by
    rw [hs1drop, hRdrop]
  have h_n1 : ((s1.drop ↑iFin).drop (d + 1)).prod = 1 := by
    rw [hdrop]
    rfl
  have h_row_prod :
    nRow = (((s1.drop ↑iFin).take (d + 1)).rotate 1).prod := by
    dsimp only [nRow]
    rw [hkHead, hs1drop, hRtake, hRdrop]
    simp
  let q0 : Fin (((s1.drop ↑iFin).take (d + 1)).rotate 1).prod :=
    Fin.cast h_row_prod u
  let r0 : Fin ((s1.drop ↑iFin).drop (d + 1)).prod :=
    ⟨0, by rw [h_n1]; decide⟩
  refine Eq.trans
    (flatten_at (v := _) (idx := _) (q := q0) (r := r0)
      (h := by
        simp only [Fin.val_cast, q0, r0, h_n1, Nat.mul_one, Nat.add_zero])) ?_
  have h_rot :
    (((s1.drop ↑iFin).take (d + 1)).drop (1 % ((s1.drop ↑iFin).take (d + 1)).length)).prod * (((s1.drop ↑iFin).take (d + 1)).take (1 % ((s1.drop ↑iFin).take (d + 1)).length)).prod =
      (((s1.drop ↑iFin).take (d + 1)).rotate 1).prod := by
    rw [Rotate.eq.AppendDrop__Take]
    simp [List.prod_append]
  have hcast2 := GetCast.eq.Get.of.Eq.fun
    (h := h_rot)
    (v := Function.flatten
      (Function.transpose
        (Function.splitAt
          (Function.splitAt (Function.splitAt A.data (↑iFin) a) (d + 1))
          (1 % ((s1.drop ↑iFin).take (d + 1)).length))))
    (i := q0)
  erw [hcast2]
  let ec := Fin.cast h_rot.symm q0
  let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul ec.isLt
  have hgetE := GetFlatten.eq.Get.of.Eq_AddMul.fun
    (v := Function.transpose
      (Function.splitAt
        (Function.splitAt (Function.splitAt A.data (↑iFin) a) (d + 1))
        (1 % ((s1.drop ↑iFin).take (d + 1)).length)))
    (t := ec.val) h_qₑrₑ
  simp only [GetElem.getElem] at hgetE ⊢
  erw [hgetE]
  simp only [Function.transpose]
  have hsplitOuter := GetSplitAt.eq.Get_AddMul_ProdDrop.fun
    (s := (s1.drop ↑iFin).take (d + 1))
    (d := 1 % ((s1.drop ↑iFin).take (d + 1)).length)
    (v := Function.splitAt (Function.splitAt A.data (↑iFin) a) (d + 1))
    rₑ qₑ
  simp only [GetElem.getElem] at hsplitOuter
  rw [hsplitOuter]
  repeat rw [split_apply]
  let iNeg : Fin s.length := ⟨i + d, by have := NeZero.pos i; have := NeZero.pos d; omega⟩
  let size : ℕ := (1 - (-d : ℤ)).toNat
  have hsize : size = d + 1 := ToNatSub_Neg.eq.Add_1 d
  let Q : List ℕ :=
    s.take (s.length - size) ++ (s.drop (s.length - size)).rotate (size ⊓ s.length - 1)
  have hsub : s.length - size = i := by rw [hsize, hlen]; omega
  have hmin : size ⊓ s.length - 1 = d := by rw [hsize]; omega
  have hQ : Q = s1 := by
    dsimp only [Q]
    simpa only [hsub, hmin] using hs1eq.symm
  let tail : NDArray α Q := X.permuteTail size
  let c : NDArray α s1 := cast (congrArg (NDArray α) hQ) tail
  have hAraw := Tensor.Permute.eq.Ite.ndarray X iNeg (-d)
  rw [dite_eq_right (by omega : (-d : ℤ) ≠ 0)] at hAraw
  rw [dite_eq_right (by omega : ¬ (-d : ℤ) > 0)] at hAraw
  rw [dite_eq_left (show iNeg.val = s.length - 1 by simp [iNeg]; omega)] at hAraw
  have hAc : A = c := by
    simp only [A]
    exact hAraw.trans (by congr 1)
  rw [hAc]
  simp only [c, tail, NDArray.permuteTail]
  unfold Function.map
  rw [ndCastData hQ]
  dsimp only
  have hmod1 : 1 % R.length = 1 := Nat.mod_eq_of_lt (by rw [hRlen]; omega)
  simp only [hs1drop, hRtake, hRdrop, hmod1, List.prod_nil, Nat.mul_one]
  erw [hcastEval]
  case h =>
    simp only [hsub, hmin]
    rw [hQ, hs1eq]
    rw [List.prod_append]
  let Srow := (s1.drop ↑iFin).take (d + 1)
  have hSrow : Srow = R := by
    dsimp only [Srow]
    rw [hs1drop, hRtake]
  have hk1 : 1 % Srow.length = 1 := by rwa [hSrow]
  have hqTy : (Srow.drop (1 % Srow.length)).prod = (R.drop 1).prod := by
    rw [hk1, hSrow]
  have hrTy : (Srow.take (1 % Srow.length)).prod = (R.take 1).prod := by
    rw [hk1, hSrow]
  let qR : Fin (R.drop 1).prod := Fin.cast hqTy qₑ
  let rR : Fin (R.take 1).prod := Fin.cast hrTy rₑ
  let RTail : List ℕ := (s.drop (s.length - size)).rotate (size ⊓ s.length - 1)
  have hRTail : RTail = R := by
    dsimp only [RTail]
    rw [hsub, hmin]
  have hTakeTail : s.take (s.length - size) = s1.take ↑iFin := by
    rw [hsub, hs1take]
  let MT : ℕ := (s.take (s.length - size)).prod
  let NT : ℕ := RTail.prod
  let aTail : Fin MT := Fin.cast (congrArg List.prod hTakeTail).symm a
  have hjLt : rR.val * (R.drop 1).prod + qR.val < R.prod := by
    rw [← List.prod_take_mul_prod_drop R 1]
    exact AddMul.lt.Mul rR qR
  let jRow : Fin R.prod := ⟨rR.val * (R.drop 1).prod + qR.val, hjLt⟩
  let jTail : Fin NT := Fin.cast (congrArg List.prod hRTail).symm jRow
  have hNT : NT = R.prod := congrArg List.prod hRTail
  apply Eq.trans
  ·
    apply flatten_at (q := aTail) (r := jTail)
    simp only [Fin.val_cast, aTail, jTail, jRow, qR, rR, hNT]
    have hr0 : (↑r0 : ℕ) = 0 := rfl
    rw [hr0, Nat.add_zero]
  have hmodD : d % T.length = d := Nat.mod_eq_of_lt (by rw [hTlen]; omega)
  have hRdef : R = T.drop d ++ T.take d := by
    simp only [R, List.rotate, hmodD, List.splitAt_eq]
  have hTdLen : (T.drop d).length = 1 := by
    rw [List.length_drop, hTlen]
    omega
  have hR1 : R.take 1 = T.drop d := by
    rw [hRdef]
    simp [hTdLen]
  have hRd : R.drop 1 = T.take d := by
    rw [hRdef]
    simp [hTdLen]
  let S0 : List ℕ := s.drop (s.length - size)
  let k0 : ℕ := (size ⊓ s.length - 1) % S0.length
  have hS0 : S0 = T := by
    dsimp only [S0, T]
    rw [hsub]
  have hk0 : k0 = d := by
    dsimp only [k0, S0]
    rwa [hmin, hsub]
  have hS0drop : S0.drop k0 = T.drop d := by rw [hk0, hS0]
  have hS0take : S0.take k0 = T.take d := by rw [hk0, hS0]
  have hRotRow : S0.drop k0 ++ S0.take k0 = R := by
    rw [hS0drop, hS0take, hRdef]
  simp only [NDArray.rotate]
  erw [hcastEval]
  case h =>
    rw [hRotRow, hNT]
  erw [hcastEval]
  case h =>
    rw [hS0drop, hS0take]
    rw [List.prod_append]
  let mRot : ℕ := (S0.drop k0).prod
  let nRot : ℕ := (S0.take k0).prod
  have hrRotTy : (R.take 1).prod = mRot := by
    dsimp only [mRot]
    rw [hR1, hS0drop]
  have hqRotTy : (R.drop 1).prod = nRot := by
    dsimp only [nRot]
    rw [hRd, hS0take]
  let qRot : Fin nRot := qR.cast hqRotTy
  let rRot : Fin mRot := rR.cast hrRotTy
  apply Eq.trans
  ·
    apply flatten_at (q := rRot) (r := qRot)
    simp only [Fin.val_cast, rRot, qRot, rR, qR, jTail, jRow, hqRotTy]
  simp only [Function.transpose]
  repeat rw [split_apply]
  apply congrArg X.data
  apply Fin.ext
  simp only [Fin.val_cast, aTail, qRot, rRot, qR, rR, mRot, nRot, hsub, hmin]
  have hTi : s.drop i = T := rfl
  rw [hTi]
  rw [hmodD]
  have hTA :
    (((s1.drop ↑iFin).take (d + 1)).take
      (1 % ((s1.drop ↑iFin).take (d + 1)).length)).prod = (T.drop d).prod := by
    rw [hk1, hs1drop, hRtake, hR1]
  have h_qrT : (↑ec : ℕ) = ↑qₑ * (T.drop d).prod + ↑rₑ := by
    have h := h_qₑrₑ
    simp only [hTA] at h
    exact h
  have hu : (↑u : ℕ) = ↑qₑ * (T.drop d).prod + ↑rₑ := calc
    _ = ↑q0 := by simp only [q0, Fin.val_cast]
    _ = ↑ec := by simp only [ec, Fin.val_cast]
    _ = ↑qₑ * (T.drop d).prod + ↑rₑ := h_qrT
  rw [h_au, hu]
  simp only [hnRow]


-- created on 2025-10-26
-- updated on 2026-12-27
