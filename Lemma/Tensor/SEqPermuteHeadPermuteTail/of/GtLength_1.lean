import Def.Tensor.Tensor_Rotate.Nat
import Lemma.Nat.AddMul.lt.Mul.of.Lt.Lt
import Lemma.Nat.EqAddSub.of.Gt
import Lemma.List.RotateRotate.eq.Rotate_Add
import Lemma.List.ProdRotate.eq.Prod
import Lemma.List.EqRotate_Length
import Lemma.List.TailRotate.eq.Take.of.GtLength_0
import Lemma.List.TakeRotate.eq.Drop.of.EqLength_Add
import Lemma.List.TakeRotate.eq.Drop
import Lemma.List.DropRotate.eq.Take
import Lemma.Nat.DivAddMul.eq.Add_Div.of.Gt_0
import Lemma.Nat.EqMul_1
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Tensor.PermuteTail.as.Rotate.of.LeLength
import Lemma.Tensor.PermuteHead.as.Rotate.of.LeLength
open Nat List Bool Tensor Vector Fin Set


@[path]
private lemma main
-- given
  (h : s.length > 1)
  (X : Tensor α s) :
-- imply
  (X.permuteTail s.length).permuteHead s.length ≃ X := by
-- proof
  have h_0 := Gt_0.of.Gt h
  unfold Tensor.permuteTail Tensor.permuteHead
  simp
  apply SEq.of.SEqDataS.Eq
  ·
    simp_all [Drop.eq.Nil.of.LeLength, EqTake.of.LeLength]
    simp [EqAddSub.of.Gt h]
  ·
    simp
    apply SEqCast.of.SEq.Eq
    ·
      rw [MulProdS.eq.ProdAppend]
    ·
      apply SEq.of.All_EqGetS.Eq
      ·
        intro t
        have h_t := t.isLt
        have h_drop := Drop.eq.Nil.of.LeLength (show (s.rotate (s.length - 1)).length ≤ s.length by simp)
        simp
        rw [GetFlatten.eq.Get.of.Eq_AddMul (i := ⟨t, by simp [h_drop] at h_t; simpa⟩) (j := ⟨0, by simp [h_drop]⟩) (by simp [h_drop])]
        unfold Tensor.rotate
        simp [GetElem.getElem]
        repeat rw [GetCast.eq.Get.of.Eq.fin]
        ·
          simp
          have : ((s.take (s.length - s.length) ++ (s.drop (s.length - s.length)).rotate (s.length ⊓ s.length - 1)).drop s.length).prod = 1 := by
            simp [h_drop]
          simp only [EqMul_1.of.Eq_1 this] at h_t
          simp only [Rotate.eq.AppendDrop__Take (n := 1), ProdAppend.eq.MulProdS] at h_t
          let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
          have h_q := q.isLt
          have h_r := r.isLt
          rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
          rw [GetTranspose.eq.Get.fin]
          repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          simp_all [Drop.eq.Nil.of.LeLength, EqTake.of.LeLength]
          simp [EqMod.of.Lt h] at h_q h_r
          rw [TailRotate.eq.Take.of.GtLength_0 (by omega)] at h_q
          rw [TakeRotate.eq.Drop.of.EqLength_Add (by omega)] at h_r
          let s' := s.drop (s.length - s.length)
          have h_lt : r * (s.take (s.length - 1)).prod + q < (s'.drop ((s.length ⊓ s.length - 1) % s'.length)).prod * (s'.take ((s.length ⊓ s.length - 1) % s'.length)).prod := by
            simp [s']
            apply AddMul.lt.Mul.of.Lt.Lt h_r h_q
          simp [EqMod.of.Lt h]
          simp [TailRotate.eq.Take.of.GtLength_0 (by omega)]
          rw [GetCast.eq.Get.of.Eq.fin]
          ·
            have := h_lt
            simp [s'] at this
            rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (i := ⟨0, by simp⟩) (j := ⟨r * (s.take (s.length - 1)).prod + q, by simpa [Rotate.eq.AppendDrop__Take]⟩) (by simp)]
            simp
            rw [GetCast.eq.Get.of.Eq.fin]
            ·
              let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
              let ⟨h_q'_div, h_r'_div⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
              simp [s'] at h_q'_div h_r'_div
              rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
              rw [GetTranspose.eq.Get.fin]
              repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
              apply congrArg
              simp [TakeRotate.eq.Drop.of.EqLength_Add (show s.length = s.length - 1 + 1 by omega)]
              simp [h_q'_div, h_r'_div]
              simp [EqMod.of.Lt h_q]
              rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)]
              simp
              right
              exact h_q
            ·
              simp [Rotate.eq.AppendDrop__Take]
          ·
            rw [MulProdS.eq.ProdAppend]
        ·
          simp [Rotate.eq.AppendDrop__Take]
      ·
        simp [ProdRotate.eq.Prod]

@[path]
private lemma ndarray
-- given
  (h : s.length > 1)
  (X : NDArray α s) :
-- imply
  (X.permuteTail s.length).permuteHead s.length ≃ X := by
-- proof
  have hTail : X.permuteTail s.length ≃ X.rotate (s.length - 1) :=
    PermuteTail.as.Rotate.of.LeLength.ndarray (le_refl _) X
  apply (PermuteHead.as.Rotate.of.LeLength.ndarray
    (s := s.take (s.length - s.length) ++ (s.drop (s.length - s.length)).rotate (s.length ⊓ s.length - 1))
    (n := s.length) (by simp [List.length_rotate]) (X.permuteTail s.length)).trans
  apply SEq.trans
  ·
    have hTailShape := hTail.left
    have hdata : (X.permuteTail s.length).data ≍ (X.rotate (s.length - 1)).data :=
      (SEqDataS.of.SEq.Eq.ndarray hTailShape hTail).right
    constructor
    · exact congrArg (fun t => t.rotate 1) hTailShape
    ·
      have hrot {t u : List ℕ} (ht : t = u) (Y : NDArray α t) (Z : NDArray α u)
        (h : Y.data ≍ Z.data) : Y.rotate 1 ≍ Z.rotate 1 := by
          subst u
          cases Y with
          | mk y =>
            cases Z with
            | mk z =>
              have : y ≍ z := h
              cases this
              rfl
      exact hrot hTailShape _ _ hdata
  ·
    have hshape : (s.rotate (s.length - 1)).rotate 1 = s := by
      rw [RotateRotate.eq.Rotate_Add]
      have hsum : s.length - 1 + 1 = s.length := by omega
      rw [hsum, EqRotate_Length]
    apply SEq.of.SEqDataS.Eq.ndarray (by rw [hshape])
    apply SEq.of.All_EqGetS.Eq.fun (by simp [ProdRotate.eq.Prod, hshape])
    intro t
    have h_t := t.isLt
    have hcastEval {m p : ℕ} (h : m = p) (v : Fin m → α) (i : Fin p) :
      cast (congrArg (fun n => Fin n → α) h) v i = v (i.cast h.symm) := by
      subst h
      rfl
    have hprodRot : ((s.rotate (s.length - 1)).rotate 1).prod =
        (s.rotate (s.length - 1)).prod := ProdRotate.eq.Prod _ _
    let R := s.rotate (s.length - 1)
    have hprodR : R.prod = (R.drop (1 % R.length)).prod * (R.take (1 % R.length)).prod := by
      rw [Nat.mul_comm, ← List.prod_append, List.take_append_drop]
    let t' : Fin R.prod := t.cast hprodRot
    let t'' : Fin ((R.drop (1 % R.length)).prod * (R.take (1 % R.length)).prod) :=
      t'.cast hprodR
    have h_t'' := t''.isLt
    let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t''
    have hq := q.isLt
    have hr := r.isLt
    have hk : (s.length - 1) % s.length = s.length - 1 := by
      apply Nat.mod_eq_of_lt
      omega
    let k1 := 1 % R.length
    let P1 := (R.drop k1).prod
    let Q1 := (R.take k1).prod
    let q1 : Fin P1 := q
    let r1 : Fin Q1 := r
    have hqr1 : t''.val = q1.val * Q1 + r1.val := h_qr
    have hflat2 := GetFlatten.eq.Get.of.Eq_AddMul.fun
      (v := fun a b => Function.splitAt (X.rotate (s.length - 1)).data k1 b a) hqr1
    simp only [GetElem.getElem] at hflat2
    have hsplit2 := GetSplitAt.eq.Get_AddMul_ProdDrop.fun
      (s := R) (d := k1) (v := (X.rotate (s.length - 1)).data) (i := r1) (j := q1)
    simp only [GetElem.getElem] at hsplit2
    have houter : ((X.rotate (s.length - 1)).rotate 1).data t =
        Function.flatten (fun a b =>
          Function.splitAt (X.rotate (s.length - 1)).data k1 b a) t'' := by
      dsimp only [NDArray.rotate]
      rw [hcastEval (h := (congrArg List.prod
        (Rotate.eq.AppendDrop__Take (s.rotate (s.length - 1)) 1)).symm)]
      rw [hcastEval (h := (List.prod_append
        (l₁ := (s.rotate (s.length - 1)).drop (1 % (s.rotate (s.length - 1)).length))
        (l₂ := (s.rotate (s.length - 1)).take (1 % (s.rotate (s.length - 1)).length))).symm)]
      apply congrArg (Function.flatten (Function.transpose
        (Function.splitAt (X.rotate (s.length - 1)).data k1)))
      apply Fin.ext
      simp only [t'', t', Fin.val_cast]
    simp only [GetElem.getElem]
    rw [houter]
    apply Eq.trans hflat2
    apply Eq.trans hsplit2
    have hRlen : R.length = s.length := by
      dsimp only [R]
      rw [List.length_rotate]
    have hk1len : 1 % R.length = 1 := by
      rw [hRlen]
      apply Nat.mod_eq_of_lt
      omega
    have hsub : s.length - (s.length - 1) = 1 := by omega
    have hdropR : R.drop k1 = s.take (s.length - 1) := by
      have hd := DropRotate.eq.Take s (s.length - 1)
      rw [hk] at hd
      simpa only [k1, hk1len, hsub] using hd
    have htakeR : R.take k1 = s.drop (s.length - 1) := by
      have ht := TakeRotate.eq.Drop s (s.length - 1)
      rw [hk] at ht
      simpa only [k1, hk1len, hsub] using ht
    let k0 := s.length - 1
    have houter0 : r1.val < (s.drop k0).prod := by
      rwa [← htakeR]
    have hinner0 : q1.val < (s.take k0).prod := by
      rwa [← hdropR]
    let outer0 : Fin (s.drop k0).prod := ⟨r1.val, houter0⟩
    let inner0 : Fin (s.take k0).prod := ⟨q1.val, hinner0⟩
    have hz0 : r1.val * (R.drop k1).prod + q1.val <
        (s.drop k0).prod * (s.take k0).prod := by
      rw [← htakeR, ← hdropR]
      exact AddMul.lt.Mul r1 q1
    let z0 : Fin ((s.drop k0).prod * (s.take k0).prod) :=
      ⟨r1.val * (R.drop k1).prod + q1.val, hz0⟩
    have hqr0 : z0.val = outer0.val * (s.take k0).prod + inner0.val := by
      change r1.val * (R.drop k1).prod + q1.val = r1.val * (s.take k0).prod + q1.val
      rw [hdropR]
    have hflat1 := GetFlatten.eq.Get.of.Eq_AddMul.fun
      (v := fun outer inner => Function.splitAt X.data k0 inner outer)
      (i := outer0) (j := inner0) hqr0
    simp only [GetElem.getElem] at hflat1
    have hsplit1 := GetSplitAt.eq.Get_AddMul_ProdDrop.fun
      (s := s) (d := k0) (v := X.data) (i := inner0) (j := outer0)
    simp only [GetElem.getElem] at hsplit1
    have hprod0 : (s.rotate k0).prod = (s.drop k0).prod * (s.take k0).prod := by
      rw [Rotate.eq.AppendDrop__Take, hk]
      simp only [k0, List.prod_append]
    let zR : Fin (s.rotate k0).prod := z0.cast hprod0.symm
    have hprodMod0 : (s.rotate k0).prod =
        (s.drop (k0 % s.length)).prod * (s.take (k0 % s.length)).prod := by
      rw [Rotate.eq.AppendDrop__Take]
      simp only [List.prod_append]
    let zM : Fin ((s.drop (k0 % s.length)).prod * (s.take (k0 % s.length)).prod) :=
      zR.cast hprodMod0
    have houter1 : (X.rotate k0).data zR =
        Function.flatten (fun outer inner =>
          Function.splitAt X.data (k0 % s.length) inner outer) zM := by
      dsimp only [NDArray.rotate]
      rw [hcastEval (h := (congrArg List.prod
        (Rotate.eq.AppendDrop__Take s k0)).symm)]
      rw [hcastEval (h := (List.prod_append
        (l₁ := s.drop (k0 % s.length))
        (l₂ := s.take (k0 % s.length))).symm)]
      apply congrArg (Function.flatten (Function.transpose
        (Function.splitAt X.data (k0 % s.length))))
      apply Fin.ext
      simp only [zM, zR, z0, Fin.val_cast]
    have hk0mod : k0 % s.length = k0 := hk
    have hflat1Mod := hflat1
    have hsplit1Mod := hsplit1
    have hqr' : t''.val = q1.val * (s.drop k0).prod + r1.val := calc
      _ = q1.val * (R.take k1).prod + r1.val := h_qr
      _ = q1.val * (s.drop k0).prod + r1.val := by rw [htakeR]
    have htt : t''.val = t.val := by
      simp only [t'', t', Fin.val_cast]
    have hidxFinal : inner0.val * (s.drop k0).prod + outer0.val = t.val := by
      exact hqr'.symm.trans htt
    have hprodShape : ((s.rotate k0).rotate 1).prod = s.prod := by
      rw [ProdRotate.eq.Prod, ProdRotate.eq.Prod]
    have hboundX : inner0.val * (s.drop k0).prod + outer0.val < s.prod := by
      have hprodS0 := Prod.eq.MulProdS s k0
      rw [hprodS0]
      exact AddMul.lt.Mul inner0 outer0
    have htarget : X.data ⟨inner0.val * (s.drop k0).prod + outer0.val, hboundX⟩ =
        X.data (Fin.cast hprodShape t) := by
      apply congrArg X.data
      apply Fin.ext
      exact hidxFinal
    have hdropEq : (s.drop (k0 % s.length)).prod = (s.drop k0).prod :=
      congrArg (fun d => (s.drop d).prod) hk
    have htakeEq : (s.take (k0 % s.length)).prod = (s.take k0).prod :=
      congrArg (fun d => (s.take d).prod) hk
    let outerM : Fin (s.drop (k0 % s.length)).prod := outer0.cast hdropEq.symm
    let innerM : Fin (s.take (k0 % s.length)).prod := inner0.cast htakeEq.symm
    have hqrM : zM.val = outerM.val * (s.take (k0 % s.length)).prod + innerM.val := calc
      _ = z0.val := by simp [zM, zR, z0]
      _ = outer0.val * (s.take k0).prod + inner0.val := hqr0
      _ = outerM.val * (s.take (k0 % s.length)).prod + innerM.val := by
        have ho : outerM.val = outer0.val := Fin.val_cast hdropEq.symm outer0
        have hi : innerM.val = inner0.val := Fin.val_cast htakeEq.symm inner0
        rw [ho, hi, htakeEq]
    have hflatM := GetFlatten.eq.Get.of.Eq_AddMul.fun
      (v := fun outer inner => Function.splitAt X.data (k0 % s.length) inner outer)
      (i := outerM) (j := innerM) hqrM
    simp only [GetElem.getElem] at hflatM
    have hsplitM := GetSplitAt.eq.Get_AddMul_ProdDrop.fun
      (s := s) (d := k0 % s.length) (v := X.data) (i := innerM) (j := outerM)
    simp only [GetElem.getElem] at hsplitM
    have hboundX0 : inner0.val * (s.drop k0).prod + outer0.val < s.prod := by
      rw [Prod.eq.MulProdS s k0]
      exact AddMul.lt.Mul inner0 outer0
    have hoM : outerM.val = outer0.val := Fin.val_cast hdropEq.symm outer0
    have hiM : innerM.val = inner0.val := Fin.val_cast htakeEq.symm inner0
    have hboundM : innerM.val * (s.drop (k0 % s.length)).prod + outerM.val < s.prod := calc
      _ = inner0.val * (s.drop k0).prod + outer0.val := by rw [hoM, hiM, hdropEq]
      _ < s.prod := hboundX0
    have hvalM : innerM.val * (s.drop (k0 % s.length)).prod + outerM.val = t.val := calc
      _ = inner0.val * (s.drop k0).prod + outer0.val := by rw [hoM, hiM, hdropEq]
      _ = t.val := hidxFinal
    apply Eq.trans houter1
    apply Eq.trans hflatM
    apply Eq.trans hsplitM
    apply congrArg X.data
    apply Fin.ext
    exact hvalM


-- created on 2025-10-26
-- updated on 2026-12-20
