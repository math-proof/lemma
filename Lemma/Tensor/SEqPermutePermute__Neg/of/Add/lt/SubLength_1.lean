import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.List.Drop.eq.AppendTakeDrop
import Lemma.List.DropTakeDrop.eq.DropTake
import Lemma.List.EqPermutePermute.of.In_Ioo_Length
import Lemma.List.EqPermutePermute__Neg.of.In_Ioo_Length
import Lemma.List.Permute__Neg.eq.Append_AppendRotateTakeDrop.of.GtLength_Add_1
import Lemma.List.ProdRotate.eq.Prod
import Lemma.List.ProdTakeDrop.eq.Get.of.GtLength
import Lemma.List.ProdTakeDropPermute__Neg.eq.ProdTakeDrop.of.GtLength_Add
import Lemma.List.TakeDropTake.eq.TakeDrop
import Lemma.List.TakePermute__Neg.eq.Take.of.GtLength_Add
import Lemma.Nat.AddMulAddMul.lt.MulMul.of.Lt.Lt.Lt
import Lemma.Fin.Any_Eq_AddMul.Lt_Mul
import Lemma.Nat.Div.eq.Zero.of.Lt
import Lemma.Nat.DivAddMul.eq.Add_Div.of.Gt_0
import Lemma.Nat.DivDiv.eq.Div_Mul
import Lemma.Nat.Add.is.Eq
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Nat.ToNatSub_Neg.eq.Add_1
import Lemma.Tensor.Permute.eq.Ite
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.GetTranspose.eq.Get
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open List Nat Bool Tensor Vector Fin Set
set_option maxHeartbeats 800000


@[path]
private lemma main
  [NeZero d]
  [NeZero i]
  {s : List ℕ}
-- given
  (h : i + d < s.length - 1)
  (X : Tensor α s) :
-- imply
  have h_d := NeZero.pos d
  have h_id : i + d < s.length := by omega
  (X.permute ⟨i + d, h_id⟩ (-d)).permute ⟨i, by simp; omega⟩ d ≃ X := by
-- proof
  intro h_d h_id
  have := h
  have := h_d
  have h_i_pos := NeZero.pos i
  rw [@Tensor.Permute.eq.Ite (i := ⟨i, by simp; omega⟩) (d := d)]
  simp
  have h_permute := EqPermutePermute.of.In_Ioo_Length (s := s) (i := i) (j := i + d) ⟨by omega, by omega⟩
  simp at h_permute
  rw [EqSubAdd.left] at h_permute
  have h_toNatSub := Cast.eq.OfNat (α := ℤ) 1 ▸ ToNatSub_Neg.eq.Add 1 d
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
          simp [DropTake.eq.TakeDrop] at h_qₐ
          rw [TakeDropPermute__Neg.eq.TakeDrop.of.GtLength_Add] at h_qₐ
          rw [TakeTake.eq.Take.of.Gt h_1_lt_d1] at h_rₐ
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
          have h_d1_le_length : d + 1 ≤ s.length - i := by omega
          simp [EqMin.of.Le h_d1_le_length]
          simp [EqMod.of.Lt h_1_lt_d1]
          simp [Add_Add.eq.AddAdd (a := i)]
          simp [DropPermute__Neg.eq.Drop ⟨i + d, by omega⟩]
          simp [DropPermute__Neg.eq.Cons_TakeDrop.of.GtLength_Add h_id]
          simp [TakeAppend.eq.Take.of.GeLength (show d ≤ ((s.drop i).take d).length by simp; omega)]
          simp [TakeTake.eq.Take]
          rw [ProdTakeDrop.eq.Get.of.GtLength (by simp; omega)] at h_rₐ
          rw [GetPermute__Neg.eq.Get_Add.of.GtLength_Add (by omega)] at h_rₐ
          rw [Add_Add.eq.AddAdd] at h_r'
          rw [DropPermute__Neg.eq.Drop ⟨i + d, by grind⟩] at h_r'
          have h_lt : q * (s[i + d] * (((s.drop i).take d).prod * (s.drop (i + d + 1)).prod)) + ((rₐ * ((s.drop i).take d).prod + qₐ) * (s.drop (i + d + 1)).prod + r') < ((s.take (i + d + 1)).take ((s.take (i + d + 1)).length - (1 - -(d : ℤ)).toNat) ++ ((s.take (i + d + 1)).drop ((s.take (i + d + 1)).length - (1 - -(d : ℤ)).toNat)).rotate ((1 - -(d : ℤ)).toNat ⊓ (s.take (i + d + 1)).length - 1)).prod * (s.drop (i + d + 1)).prod := by
            rw [h_toNat]
            simp
            repeat rw [EqMin.of.Le (by omega)]
            rw [AddAdd.eq.Add_Add]
            repeat rw [EqSubAdd]
            rw [TakeTake.eq.Take.of.Gt (show i + (d + 1) > i by omega)]
            rw [← TakeDrop.eq.DropTake]
            rw [MulProdS.eq.ProdAppend]
            rw [Add_Add.eq.AddAdd (a := i)]
            rw [MulProdS.eq.ProdAppend]
            simp [ProdRotate.eq.Prod]
            rw [ProdTakeDrop.eq.Mul_ProdTakeDrop.of.GtLength_Add h_id]
            rw [MulMul.eq.Mul_Mul (a := (s.take i).prod)]
            rw [MulMul.eq.Mul_Mul (a := s[i + d])]
            apply AddMul.lt.Mul.of.Lt.Lt
            ·
              have h_q := q.isLt
              simp [TakePermute__Neg.eq.Take.of.GtLength_Add h_id] at h_q
              exact h_q
            ·
              rw [Mul_Mul.eq.MulMul (a := s[i + d])]
              apply AddMulAddMul.lt.MulMul.of.Lt.Lt.Lt h_rₐ h_qₐ h_r'
          rw [GetCast.eq.Get.of.Eq.fin]
          ·
            let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
            let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
            have h_qₑ := qₑ.isLt
            simp only [ProdAppend.eq.MulProdS] at h_qₑ
            rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₑrₑ]
            rw [GetCast.eq.Get.of.Eq.fin]
            ·
              let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.Lt_Mul h_qₑ
              let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
              have h_rₕ := rₕ.isLt
              simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_rₕ
              simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₕrₕ]
              unfold Tensor.rotate
              simp
              rw [GetCast.eq.Get.of.Eq.fin]
              ·
                let ⟨qᵢ, rᵢ, h_qᵢrᵢ⟩ := Any_Eq_AddMul.Lt_Mul h_rₕ
                let ⟨h_qᵢ_div, h_rᵢ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qᵢrᵢ
                rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qᵢrᵢ]
                rw [GetTranspose.eq.Get.fin]
                repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                apply congrArg
                simp only [h_toNat]
                simp
                rw [EqMin.of.Le (by omega)]
                rw [EqMin.of.Le (show d + 1 ≤ i + d + 1 by omega)]
                simp [AddAdd.eq.Add_Add (a := i)]
                rw [← TakeDrop.eq.DropTake]
                rw [Add_Add.eq.AddAdd (a := i)]
                rw [← TakeDrop.eq.DropTake]
                rw [ProdTakeDrop.eq.Get.of.GtLength (by omega)]
                simp [h_qr]
                rw [ProdRotate.eq.Prod]
                rw [Add_Add.eq.AddAdd (a := i)]
                simp [DropPermute__Neg.eq.Drop ⟨i + d, by omega⟩]
                simp [ProdTakeDropPermute__Neg.eq.ProdTakeDrop.of.GtLength_Add h_id]
                simp only [h_toNat] at h_qₕ_div
                simp at h_qₕ_div
                have h_id1_le_length : i + d + 1 ≤ s.length := by omega
                rw [EqMin.of.Le h_id1_le_length] at h_qₕ_div
                rw [EqMin.of.Le (show d + 1 ≤ i + d + 1 by omega)] at h_qₕ_div
                simp [AddAdd.eq.Add_Add (a := i)] at h_qₕ_div
                rw [ProdRotate.eq.Prod] at h_qₕ_div
                rw [← TakeDrop.eq.DropTake] at h_qₕ_div
                simp [h_qₕ_div]
                rw [Mul_Mul.eq.MulMul (a := s[i + d])] at h_qₑ_div
                rw [Mul_ProdTakeDrop.eq.ProdTakeDrop.of.GtLength_Add] at h_qₑ_div
                rw [Add_Add.eq.AddAdd] at h_qₑ_div
                rw [Mul_Mul.eq.MulMul] at h_qₑ_div
                rw [AddMulS.eq.MulAdd] at h_qₑ_div
                rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₑ_div
                simp [Div.eq.Zero.of.Lt h_r'] at h_qₑ_div
                simp [h_qₑ_div]
                have h_rₕ := rₕ.isLt
                simp only [h_toNat] at h_rₕ
                simp [ProdRotate.eq.Prod] at h_rₕ
                rw [EqMin.of.Le h_id1_le_length] at h_rₕ
                simp [AddAdd.eq.Add_Add (a := i)] at h_rₕ
                simp [DropTake.eq.TakeDrop] at h_rₕ
                rw [DivAddMul.eq.Add_Div.of.Gt_0 (by omega)]
                rw [MulAdd.eq.AddMulS]
                rw [MulMul.eq.Mul_Mul]
                rw [MulAdd.eq.AddMulS]
                repeat rw [AddAdd.eq.Add_Add]
                apply Add.of.Eq.left
                simp [AddAdd.eq.Add_Add (a := i)]
                rw [MulProdS.eq.ProdAppend]
                rw [AppendTakeDrop.eq.Drop]
                rw [ProdTakeDrop.eq.MulProdTakeDrop.of.GtLength_Add h_id]
                rw [Div_Mul.eq.DivDiv]
                rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)]
                simp [Div.eq.Zero.of.Lt h_qₐ]
                simp [Div.eq.Zero.of.Lt h_rₐ]
                simp [h_q'r']
                rw [Add_Add.eq.AddAdd]
                rw [DropPermute__Neg.eq.Drop ⟨i + d, by omega⟩]
                simp [h_qₐrₐ]
                rw [EqMin.of.Le h_d1_le_length]
                rw [EqMod.of.Lt h_1_lt_d1]
                rw [TakeTake.eq.Take.of.Gt h_1_lt_d1]
                rw [ProdTakeDrop.eq.Get.of.GtLength (by simp; omega)]
                rw [GetPermute__Neg.eq.Get_Add.of.GtLength_Add (by omega)]
                simp only [h_toNat] at h_qᵢ_div h_rᵢ_mod h_rₕ_mod
                simp [EqMin.of.Le h_id1_le_length] at h_qᵢ_div h_rᵢ_mod h_rₕ_mod
                simp [AddAdd.eq.Add_Add (a := i)] at h_qᵢ_div h_rᵢ_mod h_rₕ_mod
                rw [Add_Add.eq.AddAdd] at h_qᵢ_div h_rᵢ_mod h_rₕ_mod
                rw [TakeDropTake.eq.TakeDrop] at h_qᵢ_div h_rᵢ_mod
                simp [h_qᵢ_div, h_rᵢ_mod]
                simp [ProdRotate.eq.Prod] at h_rₕ_mod
                simp [AddAdd.eq.Add_Add (a := i)] at h_rₕ_mod
                simp [DropTake.eq.TakeDrop] at h_rₕ_mod
                rw [ProdTakeDrop.eq.MulProdTakeDrop.of.GtLength_Add (by omega)] at h_rₕ_mod h_qₑ_div
                simp [h_rₕ_mod]
                simp [h_qₑ_div]
                rw [Mul_Mul.eq.MulMul, MulMul.comm, Add_Add.eq.AddAdd, AddMulS.eq.MulAdd]
                simp [EqMod.of.Lt h_qₐ]
                rw [MulAdd.eq.AddMulS]
                rw [MulAdd.eq.AddMulS]
                rw [AddAdd.eq.Add_Add]
                rw [AddAdd.eq.Add_Add (c := (r' : ℕ))]
                apply Add.of.Eq.left
                rw [EqMod.of.Lt]
                ·
                  rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)]
                  rw [MulAdd.eq.AddMulS]
                  rw [AddAdd.eq.Add_Add]
                  apply Add.of.Eq.left
                  simp [Div.eq.Zero.of.Lt h_qₐ]
                  simp [h_rₑ_mod]
                  rw [Add_Add.eq.AddAdd]
                  repeat rw [Mul_Mul.eq.MulMul]
                  simp [AddMulS.eq.MulAdd]
                  rw [EqMod.of.Lt h_r']
                ·
                  rw [mul_comm (b := s[i + d])]
                  apply AddMul.lt.Mul.of.Lt.Lt h_rₐ h_qₐ
              ·
                rw [MulProdS.eq.ProdAppend]
                rw [Rotate.eq.AppendDrop__Take]
            ·
              rw [MulProdS.eq.ProdAppend]
          ·
            rw [h_toNat]
            rw [MulProdS.eq.ProdAppend]
            rw [EqMin.of.Le (by simp; omega), EqSubAdd]
            simp
            rw [EqMin.of.Le (by omega)]
            repeat rw [MulProdS.eq.ProdAppend]
            apply congrArg
            rw [AddAdd.eq.Add_Add]
            rw [EqSubAdd]
            rw [TakeTake.eq.Take.of.Gt (by omega)]
            rw [Permute__Neg.eq.Append_AppendRotateTakeDrop.of.GtLength_Add_1 (by omega)]
            rw [← TakeDrop.eq.DropTake]
            rw [AddAdd.eq.Add_Add]
        ·
          rw [MulProdS.eq.ProdAppend]
        .
          rw [Rotate.eq.AppendDrop__Take]
      ·
        rw [MulProdS.eq.ProdAppend]
    ·
      rw [MulProdS.eq.ProdAppend]
      rw [← Permute.eq.Append_AppendRotateTakeDrop (i := ⟨i, by simp; grind⟩)]
      rw [h_permute]

@[path]
private lemma ndarray
  [NeZero d]
  [NeZero i]
  {s : List ℕ}
-- given
  (h : i + d < s.length - 1)
  (X : NDArray α s) :
-- imply
  have h_d := NeZero.pos d
  have h_id : i + d < s.length := by omega
  (X.permute ⟨i + d, h_id⟩ (-d)).permute ⟨i, by simp; omega⟩ d ≃ X := by
-- proof
  have h_d := NeZero.pos d
  have h_i := NeZero.pos i
  have h_id : i + d < s.length := by omega
  have hshape := EqPermutePermute__Neg.of.In_Ioo_Length (s := s) (i := i + d) (j := i)
    ⟨by omega, by omega⟩
  simp at hshape
  rw [EqSubAdd.left] at hshape
  apply SEq.of.SEqDataS.Eq.ndarray hshape
  apply Vector.SEq.of.All_EqGetS.Eq.fun (h_n := congrArg List.prod hshape)
  intro t
  let P := s.take i
  let T := s.drop i
  let U := T.take (d + 1)
  let V := T.drop (d + 1)
  let W := U.rotate d
  have hPlen : P.length = i := by
    dsimp only [P]
    rw [List.length_take]
    omega
  have hTlen : T.length = s.length - i := by
    dsimp only [T]
    rw [List.length_drop]
  have hUlen : U.length = d + 1 := by
    dsimp only [U]
    rw [List.length_take, hTlen]
    omega
  have hWlen : W.length = d + 1 := by
    dsimp only [W]
    rw [List.length_rotate, hUlen]
  have hVlen : V.length = T.length - (d + 1) := by
    dsimp only [V]
    rw [List.length_drop]
  have hTUV : T = U ++ V := by
    dsimp only [U, V]
    exact (List.take_append_drop (d + 1) T).symm
  have hPT : P ++ T = s := by
    dsimp only [P, T]
    exact List.take_append_drop i s
  have hUVprod : T.prod = U.prod * V.prod := by
    rw [hTUV, List.prod_append]
  have hTprod : s.prod = P.prod * T.prod := by
    rw [← List.prod_append, hPT]
  have hWrotate : W.rotate 1 = U := by
    dsimp only [W]
    rw [List.rotate_rotate]
    have h : d + 1 = U.length := hUlen.symm
    rw [h]
    exact List.rotate_length U
  let s1 := s.permute ⟨i + d, h_id⟩ (-d)
  let A : NDArray α s1 := X.permute ⟨i + d, h_id⟩ (-d)
  have hs1len : s1.length = s.length := by
    dsimp only [s1]
    rw [List.length_permute]
  have hs1eq : s1 = P ++ (W ++ V) := by
    dsimp only [s1, P, W, U, T, V]
    rw [Permute__Neg.eq.Append_AppendRotateTakeDrop.of.GtLength_Add_1 (s := s) (i := i) (d := d) (by omega)]
    rw [List.drop_drop]
    congr 2
  let iFin : Fin s1.length := ⟨i, by rw [hs1len]; omega⟩
  have hBeq := Tensor.Permute.eq.Ite.ndarray A iFin d
  rw [hBeq]
  rw [dite_eq_right (by omega : (d : ℤ) ≠ 0)]
  rw [dite_eq_left (by omega : (d : ℤ) > 0)]
  have hiFin_val : iFin.val ≠ 0 := by simp [iFin]; omega
  rw [dite_eq_right hiFin_val]
  let R := W ++ V
  have hival : iFin.val = i := rfl
  have hs1take : s1.take iFin.val = P := by
    rw [hival, hs1eq, ← hPlen, List.take_left]
  have hs1drop : s1.drop iFin.val = R := by
    rw [hival, hs1eq, ← hPlen, List.drop_left]
  have hRtake : R.take (d + 1) = W := by
    dsimp only [R]
    simpa only [← hWlen] using List.take_left
  have hRdrop : R.drop (d + 1) = V := by
    dsimp only [R]
    simpa only [← hWlen] using List.drop_left
  have hRprod : R.prod = T.prod := by
    dsimp only [R]
    rw [List.prod_append, ProdRotate.eq.Prod, hTUV, List.prod_append]
  have hkHead : ((d : ℤ) + 1).toNat = d + 1 := by omega
  let nRow : ℕ :=
    (((s1.drop iFin.val).take ((d : ℤ) + 1).toNat).rotate 1 ++ (s1.drop iFin.val).drop ((d : ℤ) + 1).toNat).prod
  have hnRow : nRow = T.prod := by
    dsimp only [nRow]
    rw [hkHead, hs1drop, hRtake, hRdrop, hWrotate, ← hTUV]
  have hOuterProd : (s1.take iFin.val).prod * nRow = (s1.permute iFin d).prod := by
    rw [ProdPermute.eq.MulProd_ProdAppend (s := s1) (i := iFin) (d := d)]
    dsimp only [nRow]
    rw [hkHead]
  have htRow : t.val < (s1.take iFin.val).prod * nRow := by
    simpa only [hOuterProd] using t.isLt
  have hcastEval {β : Type _} {m p : ℕ} (h : m = p) (v : Fin m → β) (j : Fin p) := by
    simpa only [GetElem.fin] using GetCast.eq.Get.of.Eq.fun h v j
  have split_apply : ∀ {β : Type _} {S : List ℕ} {dd : ℕ} (v : Fin S.prod → β)
    (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
    Function.splitAt v dd ii jj =
      v ⟨ii.val * (S.drop dd).prod + jj.val,
        by rw [← List.prod_take_mul_prod_drop S dd]; exact AddMul.lt.Mul ii jj⟩ := by
    intro β S dd v ii jj
    exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v ii jj
  have flatten_at : ∀ {β : Type _} {m n : ℕ} (v : Fin m → Fin n → β) (idx : Fin (m * n))
    (q : Fin m) (r : Fin n) (h : idx.val = q.val * n + r.val),
    Function.flatten v idx = v q r := by
    intro β m n v idx q r h
    have h_k : idx = finProdFinEquiv (q, r) := by
      apply Fin.ext
      simp [h, Nat.mul_comm, Nat.add_comm]
    simp [h_k, Function.flatten, Equiv.symm_apply_apply]
  have uniq_mul_add :
    ∀ {n a b r₁ r₂ : ℕ}, r₁ < n → r₂ < n →
        a * n + r₁ = b * n + r₂ → a = b ∧ r₁ = r₂ := by
    intro n a b r₁ r₂ h₁ h₂ h
    have hm₁ : (a * n + r₁) % n = r₁ := by
      simp [Nat.mod_eq_of_lt h₁]
    have hm₂ : (b * n + r₂) % n = r₂ := by
      simp [Nat.mod_eq_of_lt h₂]
    have hr : r₁ = r₂ := by rw [← hm₁, h, hm₂]
    subst hr
    exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h), rfl⟩
  let ⟨a, u, h_au⟩ := Any_Eq_AddMul.Lt_Mul htRow
  simp only [GetElem.getElem]
  erw [hcastEval]
  case h => exact hOuterProd
  rw [flatten_at (q := a) (r := u) (h := by simp [Fin.val_cast]; exact h_au)]
  unfold NDArray.permuteHead
  simp
  erw [hcastEval]
  case h =>
    rw [hs1drop, hRtake, hRdrop, hWrotate]
    exact hUVprod.symm.trans hnRow.symm
  unfold NDArray.rotate
  simp
  let S1 := (s1.drop iFin.val).take (d + 1)
  let Rv := (s1.drop iFin.val).drop (d + 1)
  have hS1 : S1 = W := by
    dsimp only [S1]
    rw [hs1drop, hRtake]
  have hRv : Rv = V := by
    dsimp only [Rv]
    rw [hs1drop, hRdrop]
  have hS1len : S1.length = d + 1 := by
    rw [hS1, hWlen]
  have hk1 : 1 % S1.length = 1 := by
    rw [hS1len]
    exact Nat.mod_eq_of_lt (by omega)
  have hu_lt : u.val < U.prod * V.prod := by
    have := u.isLt
    omega
  let ⟨uQ, uV, h_uV⟩ := Any_Eq_AddMul.Lt_Mul hu_lt
  have hS1rotprod : (S1.rotate 1).prod = U.prod := by
    rw [hS1, hWrotate]
  have hRvprod : Rv.prod = V.prod := by
    rw [hRv]
  let q0 : Fin (S1.rotate 1).prod := Fin.cast hS1rotprod.symm uQ
  let r0 : Fin Rv.prod := Fin.cast hRvprod.symm uV
  refine Eq.trans
    (flatten_at (v := _) (idx := _) (q := q0) (r := r0)
      (h := by
        simp only [Fin.val_cast, q0, r0]
        rwa [hRvprod])) ?_
  have h_rot :
    (S1.drop (1 % S1.length)).prod * (S1.take (1 % S1.length)).prod =
      (S1.rotate 1).prod := by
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
    (s := S1)
    (d := 1 % S1.length)
    (v := Function.splitAt (Function.splitAt A.data (↑iFin) a) (d + 1))
    rₑ qₑ
  simp only [GetElem.getElem] at hsplitOuter
  rw [hsplitOuter]
  repeat rw [split_apply]
  let iNeg : Fin s.length := ⟨i + d, h_id⟩
  have hAraw := Tensor.Permute.eq.Ite.ndarray X iNeg (-d)
  rw [dite_eq_right (by omega : (-d : ℤ) ≠ 0)] at hAraw
  rw [dite_eq_right (by omega : ¬ (-d : ℤ) > 0)] at hAraw
  rw [dite_eq_right (show iNeg.val ≠ s.length - 1 by simp [iNeg]; omega)] at hAraw
  dsimp only [A, iNeg] at hAraw ⊢
  rw [hAraw]
  let S0 := s.take (i + d + 1)
  let V0 := s.drop (i + d + 1)
  let size := (1 - (-d : ℤ)).toNat
  have hsize : size = d + 1 := ToNatSub_Neg.eq.Add_1 d
  have hsize' : (1 - (-d : ℤ)).toNat = d + 1 := hsize
  have hS0len : S0.length = i + d + 1 := by
    dsimp only [S0]
    rw [List.length_take]
    omega
  have hS0 : S0 = P ++ U := by
    dsimp only [S0, P, U]
    rw [show i + d + 1 = i + (d + 1) by omega, List.take_add]
  have hV0 : V0 = V := by
    dsimp only [V0, V, T]
    rw [List.drop_drop]
    congr 1
  have hS0take : S0.take i = P := by
    rw [hS0, ← hPlen, List.take_left]
  have hS0drop : S0.drop i = U := by
    rw [hS0, ← hPlen, List.drop_left]
  dsimp only
  erw [hcastEval]
  case h =>
    rw [hsize']
    have hKlen : (s.take (i + d + 1)).length = i + d + 1 := by
      rw [List.length_take]
      omega
    rw [hKlen]
    rw [show i + d + 1 - (d + 1) = i by omega]
    have hmin : (d + 1) ⊓ (i + d + 1) - 1 = d := by
      rw [Nat.min_eq_left (by omega : d + 1 ≤ i + d + 1)]
      omega
    rw [hmin]
    have htake : (s.take (i + d + 1)).take i = P := by
      rw [List.take_take, Nat.min_eq_left (by omega : i ≤ i + d + 1)]
    have hdrop : (s.take (i + d + 1)).drop i = U := by
      rw [List.drop_take, show i + d + 1 - i = d + 1 by omega]
    rw [htake, hdrop, show s.drop (i + d + 1) = V from hV0, hs1eq]
    simp only [W, List.prod_append, Nat.mul_assoc]
  have hWdef : W = U.drop d ++ U.take d := by
    dsimp only [W]
    rw [Rotate.eq.AppendDrop__Take]
    have hmod : d % U.length = d := by
      rw [hUlen]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
  have hWdrop1 : W.drop 1 = U.take d := by
    rw [hWdef]
    have hlen : (U.drop d).length = 1 := by
      rw [List.length_drop, hUlen]
      omega
    rw [← hlen, List.drop_left]
  have hWtake1 : W.take 1 = U.drop d := by
    rw [hWdef]
    have hlen : (U.drop d).length = 1 := by
      rw [List.length_drop, hUlen]
      omega
    rw [← hlen, List.take_left]
  have hS1drop : S1.drop (1 % S1.length) = U.take d := by
    rw [hk1, hS1, hWdrop1]
  have hS1take : S1.take (1 % S1.length) = U.drop d := by
    rw [hk1, hS1, hWtake1]
  have hS0sub : S0.length - size = i := by
    rw [hS0len, hsize]
    omega
  have hrot : size ⊓ S0.length - 1 = d := by
    rw [hsize, hS0len]
    rw [Nat.min_eq_left (by omega : d + 1 ≤ i + d + 1)]
    omega
  have hKlen : (s.take (i + d + 1)).length = i + d + 1 := by
    rw [List.length_take]
    omega
  have htakeK : (s.take (i + d + 1)).take i = P := by
    rw [List.take_take, Nat.min_eq_left (by omega : i ≤ i + d + 1)]
  have hdropK : (s.take (i + d + 1)).drop i = U := by
    rw [List.drop_take, show i + d + 1 - i = d + 1 by omega]
  have hKsub : (s.take (i + d + 1)).length - size = i := by
    rw [hKlen, hsize]
    omega
  have hKrot : size ⊓ (s.take (i + d + 1)).length - 1 = d := by
    rw [hKlen, hsize]
    rw [Nat.min_eq_left (by omega : d + 1 ≤ i + d + 1)]
    omega
  let TailShape :=
    S0.take (S0.length - size) ++ (S0.drop (S0.length - size)).rotate (size ⊓ S0.length - 1)
  have hTailShape : TailShape = P ++ W := by
    dsimp only [TailShape]
    rw [hS0sub, hS0take, hS0drop, hrot]
  simp only [NDArray.permuteTail]
  unfold Function.map
  have hWprod_eq : W.prod = (U.drop d).prod * (U.take d).prod := by
    rw [hWdef, List.prod_append]
  have hS1drop_prod : (s1.drop iFin.val).prod = W.prod * V.prod := by
    rw [hs1drop, show R = W ++ V from rfl, List.prod_append]
  have hS1drop_drop : (s1.drop iFin.val).drop (d + 1) = V := by
    rw [hs1drop, hRdrop]
  have hP1 : ((s1.drop iFin.val).drop (d + 1)).prod = V.prod := hRvprod
  have hP2 : V0.prod = V.prod := congrArg List.prod hV0
  have hS1takeprod : (S1.take (1 % S1.length)).prod = (U.drop d).prod := congrArg List.prod hS1take
  have hS1dropprod : (S1.drop (1 % S1.length)).prod = (U.take d).prod := congrArg List.prod hS1drop
  let rU : Fin (U.drop d).prod := Fin.cast hS1takeprod rₑ
  let qU : Fin (U.take d).prod := Fin.cast hS1dropprod qₑ
  have hwIdx_lt : rU.val * (U.take d).prod + qU.val < W.prod := by
    rw [hWprod_eq]
    exact AddMul.lt.Mul rU qU
  let wIdx : Fin W.prod := ⟨rU.val * (U.take d).prod + qU.val, hwIdx_lt⟩
  let aP : Fin P.prod := Fin.cast (congrArg List.prod hs1take) a
  have hrowIdx_lt : aP.val * W.prod + wIdx.val < (P ++ W).prod := by
    rw [List.prod_append]
    exact AddMul.lt.Mul aP wIdx
  let rowIdx : Fin ((P ++ W).prod) := ⟨aP.val * W.prod + wIdx.val, hrowIdx_lt⟩
  have hRvV0 : Rv.prod = V0.prod := hRvprod.trans (congrArg List.prod hV0).symm
  let colV0 : Fin V0.prod := r0.cast hRvV0
  let qTail : Fin TailShape.prod := Fin.cast (congrArg List.prod hTailShape).symm rowIdx
  refine Eq.trans
    (flatten_at (v := _) (idx := _) (q := qTail) (r := colV0)
      (h := by
        simp only [qTail, rowIdx, wIdx, aP, Fin.val_cast]
        have hrU : rU.val = rₑ.val := by simp [rU]
        have hqU : qU.val = qₑ.val := by simp [qU]
        have hcol : colV0.val = r0.val := by simp [colV0]
        rw [← hrU, ← hqU, ← hcol, hS1drop_prod, hS1dropprod, hP1, hP2.symm]
        ring)) ?_
  erw [hcastEval]
  case h =>
    have hsub : (s.take (i + d + 1)).length - (d + 1) = i := by
      rw [hKlen]
      omega
    have hmin : (d + 1) ⊓ (i + d + 1) - 1 = d := by
      rw [Nat.min_eq_left (by omega : d + 1 ≤ i + d + 1)]
      omega
    have hm :
      ((s.take (i + d + 1)).take ((s.take (i + d + 1)).length - (1 - (-d : ℤ)).toNat)).prod = P.prod := by
      rw [hsize', hsub, htakeK]
    have hn :
      (((s.take (i + d + 1)).drop ((s.take (i + d + 1)).length - (1 - (-d : ℤ)).toNat)).rotate
          ((1 - (-d : ℤ)).toNat ⊓ (s.take (i + d + 1)).length - 1)).prod = W.prod := by
      rw [hsize', hsub, hdropK, hKlen, hmin]
    rw [hm, hn, hTailShape, List.prod_append]
  have hTailM :
    ((s.take (i + d + 1)).take ((s.take (i + d + 1)).length - (1 - (-d : ℤ)).toNat)).prod = P.prod := by
    rw [hsize']
    have hsub : (s.take (i + d + 1)).length - (d + 1) = i := by
      rw [hKlen]
      omega
    rw [hsub, htakeK]
  have hTailN :
    (((s.take (i + d + 1)).drop ((s.take (i + d + 1)).length - (1 - (-d : ℤ)).toNat)).rotate
        ((1 - (-d : ℤ)).toNat ⊓ (s.take (i + d + 1)).length - 1)).prod = W.prod := by
    rw [hsize']
    have hsub : (s.take (i + d + 1)).length - (d + 1) = i := by
      rw [hKlen]
      omega
    have hmin : (d + 1) ⊓ (i + d + 1) - 1 = d := by
      rw [Nat.min_eq_left (by omega : d + 1 ≤ i + d + 1)]
      omega
    rw [hsub, hdropK, hKlen, hmin]
  let qP : Fin ((s.take (i + d + 1)).take ((s.take (i + d + 1)).length - (1 - (-d : ℤ)).toNat)).prod :=
    Fin.cast hTailM.symm aP
  let qW : Fin (((s.take (i + d + 1)).drop ((s.take (i + d + 1)).length - (1 - (-d : ℤ)).toNat)).rotate
      ((1 - (-d : ℤ)).toNat ⊓ (s.take (i + d + 1)).length - 1)).prod :=
    Fin.cast hTailN.symm wIdx
  rw [flatten_at (v := _) (idx := _) (q := qP) (r := qW)
    (h := by
      simp only [qP, qW, qTail, rowIdx, wIdx, aP, Fin.val_cast]
      rw [hTailN.symm])]
  unfold NDArray.rotate
  simp
  let U0 := (s.take (i + d + 1)).drop ((s.take (i + d + 1)).length - (1 - (-d : ℤ)).toNat)
  let rotIdx := (1 - (-d : ℤ)).toNat ⊓ (s.take (i + d + 1)).length - 1
  let k0 := rotIdx % U0.length
  have hU0 : U0 = U := by
    dsimp only [U0]
    rw [hsize']
    have hsub : (s.take (i + d + 1)).length - (d + 1) = i := by
      rw [hKlen]
      omega
    rw [hsub, hdropK]
  have hRotIdx : rotIdx = d := by
    dsimp only [rotIdx]
    rw [hsize']
    have hmin : (d + 1) ⊓ (s.take (i + d + 1)).length - 1 = d := by
      rw [hKlen]
      rw [Nat.min_eq_left (by omega : d + 1 ≤ i + d + 1)]
      omega
    rw [hmin]
  have hk0 : k0 = d := by
    dsimp only [k0]
    rw [hRotIdx, hU0, hUlen]
    exact Nat.mod_eq_of_lt (by omega)
  have h_rotU : (U0.drop k0).prod * (U0.take k0).prod = (U0.rotate rotIdx).prod := by
    dsimp only [k0]
    rw [Rotate.eq.AppendDrop__Take]
    simp [List.prod_append]
  have hcastRot := GetCast.eq.Get.of.Eq.fun
    (h := h_rotU)
    (v := Function.flatten
      (Function.transpose
        (Function.splitAt
          (Function.splitAt (Function.splitAt X.data (i + d + 1))
            ((s.take (i + d + 1)).length - (1 - (-d : ℤ)).toNat) qP)
          k0)))
    (i := qW)
  erw [hcastRot]
  let ecR := Fin.cast h_rotU.symm qW
  let ⟨qE, rE, h_qErE⟩ := Any_Eq_AddMul.Lt_Mul ecR.isLt
  have hgetE := GetFlatten.eq.Get.of.Eq_AddMul.fun
    (v := Function.transpose
      (Function.splitAt
        (Function.splitAt (Function.splitAt X.data (i + d + 1))
          ((s.take (i + d + 1)).length - (1 - (-d : ℤ)).toNat) qP)
        k0))
    (t := ecR.val) h_qErE
  simp only [GetElem.getElem] at hgetE ⊢
  erw [hgetE]
  simp only [Function.transpose]
  have hsplitU := GetSplitAt.eq.Get_AddMul_ProdDrop.fun
    (s := U0) (d := k0)
    (v := Function.splitAt (Function.splitAt X.data (i + d + 1))
      ((s.take (i + d + 1)).length - (1 - (-d : ℤ)).toNat) qP)
    rE qE
  simp only [GetElem.getElem] at hsplitU
  rw [hsplitU]
  repeat rw [split_apply]
  have hU0take : U0.take k0 = U.take d := by rw [hU0, hk0]
  have hU0drop : U0.drop k0 = U.drop d := by rw [hU0, hk0]
  have h_Utake : (U0.take k0).prod = (U.take d).prod := congrArg List.prod hU0take
  have h_Udrop : (U0.drop k0).prod = (U.drop d).prod := congrArg List.prod hU0drop
  let qE' : Fin (U.drop d).prod := Fin.cast h_Udrop qE
  let rE' : Fin (U.take d).prod := Fin.cast h_Utake rE
  have h_ec_eq : ecR.val = rU.val * (U.take d).prod + qU.val := by
    simp [ecR, qW, wIdx]
  have h_qErE' : ecR.val = qE'.val * (U.take d).prod + rE'.val := by
    rw [show qE'.val = qE.val by simp [qE'], show rE'.val = rE.val by simp [rE']]
    simpa only [← h_Utake] using h_qErE
  have h_uv_eq : qE'.val * (U.take d).prod + rE'.val = rU.val * (U.take d).prod + qU.val :=
    h_qErE'.symm.trans h_ec_eq
  have h_uniq := uniq_mul_add rE'.isLt qU.isLt h_uv_eq
  have hqE_val : qE.val = rU.val := by
    have h : qE'.val = qE.val := by simp [qE']
    simpa only [h] using h_uniq.1
  have hrE_val : rE.val = qU.val := by
    have h : rE'.val = rE.val := by simp [rE']
    simpa only [h] using h_uniq.2
  have huQ_decomp : uQ.val = qU.val * (U.drop d).prod + rU.val := by
    have h1 : ec.val = uQ.val := by simp [ec, q0]
    have hqUv : qU.val = qₑ.val := by simp [qU]
    have hrUv : rU.val = rₑ.val := by simp [rU]
    simpa only [← hqUv, ← hrUv, hS1takeprod] using h1.symm.trans h_qₑrₑ
  have hqP_val : qP.val = a.val := by simp [qP, aP]
  have hcolV0_val : colV0.val = uV.val := by simp [colV0, r0]
  have hU0prod : U0.prod = U.prod := congrArg List.prod hU0
  apply congrArg X.data
  apply Fin.ext
  change (qP.val * U0.prod + (rE.val * (U0.drop k0).prod + qE.val)) * V0.prod + colV0.val = t.val
  rw [hqP_val, hrE_val, hqE_val, h_Udrop]
  rw [hU0prod, ← huQ_decomp, hcolV0_val, hP2]
  rw [h_au, h_uV, hnRow, hUVprod]
  ring


-- created on 2025-10-26
-- updated on 2026-12-27
