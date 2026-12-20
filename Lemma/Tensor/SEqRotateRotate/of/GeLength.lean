import Lemma.List.EqRotateRotate.of.GeLength
import Lemma.Nat.Sub_Mod.eq.ModSub
import Lemma.List.TakeRotate.eq.Drop
import Lemma.List.DropRotate.eq.Take
import Lemma.Tensor.SEqRotate_Length
import Lemma.Tensor.SEqRotate_0
import Lemma.Nat.Sub.eq.Zero
open Vector Tensor List Bool Nat Fin Set


@[path]
private lemma main
-- given
  (h : s.length ≥ i)
  (X : Tensor α s) :
-- imply
  (X.rotate i).rotate (s.length - i) ≃ X := by
-- proof
  if h_i : i = s.length ∨ i = 0 then
    obtain h_i | h_i := h_i <;>
      subst h_i
    ·
      have := SEqRotate_0 (X.rotate s.length)
      rw [← Sub.eq.Zero s.length] at this
      apply this.trans
      apply SEqRotate_Length
    ·
      have := SEqRotate_Length (X.rotate 0)
      rw [← List.length_rotate s 0]
      apply this.trans
      apply SEqRotate_0
  else
    unfold Tensor.rotate
    apply SEq.of.SEqDataS.Eq
    ·
      rw [EqRotateRotate.of.GeLength h]
    ·
      simp
      apply SEqCast.of.SEq.Eq
      ·
        rw [MulProdS.eq.ProdAppend]
        rw [← Rotate.eq.AppendDrop__Take]
      ·
        apply SEq.of.All_EqGetS.Eq
        ·
          intro t
          have h_t := t.isLt
          let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
          simp [GetFlatten.eq.Get.of.Eq_AddMul h_qr]
          rw [GetTranspose.eq.Get.val]
          rw [GetSplitAt.eq.Get_AddMul_ProdDrop.val]
          simp at h_qr ⊢
          simp [GetElem.getElem]
          rw [GetCast.eq.Get.of.Eq.fin]
          ·
            simp at h_i
            have : NeZero i := ⟨by omega⟩
            have h_i : i < s.length := by omega
            have := Sub_Mod.eq.ModSub (m := s.length) (n := i) h_i
            let n := (List.take (i % s.length) s).prod
            let m := (List.drop (i % s.length) s).prod
            have h_r := r.isLt
            simp at h_r
            have h_take := TakeRotate.eq.Drop s i
            have h_mod := Nat.mod_eq_of_lt h_i
            rw [h_mod] at h_take
            rw [h_take] at h_r
            have h_q := q.isLt
            simp at h_q
            have h_drop := DropRotate.eq.Take s i
            rw [h_mod] at h_drop
            rw [h_drop] at h_q
            rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (i := ⟨r, by simp [h_mod, h_r]⟩) (j := ⟨q, by simpa [h_mod]⟩)]
            ·
              rw [GetTranspose.eq.Get.fin]
              rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
              simp at ⊢ h_qr
              rw [h_take] at h_qr
              simp [h_qr]
              simp [h_mod]
            ·
              simp
              left
              rw [h_drop]
              rw [h_mod]
          ·
            rw [MulProdS.eq.ProdAppend]
            rw [← Rotate.eq.AppendDrop__Take]
        ·
          rw [MulProdS.eq.ProdAppend]
          rw [← Rotate.eq.AppendDrop__Take]
          rw [EqRotateRotate.of.GeLength h]

@[path]
private lemma ndarray
-- given
  (h : s.length ≥ i)
  (X : NDArray α s) :
-- imply
  (X.rotate i).rotate (s.length - i) ≃ X := by
-- proof
  if h_i : i = s.length ∨ i = 0 then
    obtain h_i | h_i := h_i <;>
      subst h_i
    ·
      have := SEqRotate_0.ndarray (X.rotate s.length)
      rw [← Sub.eq.Zero s.length] at this
      apply this.trans
      apply SEqRotate_Length.ndarray
    ·
      have := SEqRotate_Length.ndarray (X.rotate 0)
      rw [← List.length_rotate s 0]
      apply this.trans
      apply SEqRotate_0.ndarray
  else
    unfold NDArray.rotate
    apply SEq.of.SEqDataS.Eq.ndarray
    ·
      rw [EqRotateRotate.of.GeLength h]
    ·
      simp
      apply SEqCast.of.SEq.Eq
      ·
        rw [MulProdS.eq.ProdAppend]
        rw [← Rotate.eq.AppendDrop__Take]
      ·
        apply Vector.SEq.of.All_EqGetS.Eq.fun
        ·
          intro t
          simp only [GetElem.fin]
          have hY : ((s.drop (i % s.length)).prod * (s.take (i % s.length)).prod) =
              (s.rotate i).prod := by
            rw [Rotate.eq.AppendDrop__Take s i, List.prod_append]
          let Y : Fin (s.rotate i).prod → α :=
            cast (congrArg (fun n => Fin n → α) hY)
              (Function.flatten (Function.transpose (Function.splitAt X.data (i % s.length))))
          let k' := (s.length - i) % (s.rotate i).length
          change Function.flatten (Function.transpose (Y.splitAt k')) t = X.data (Fin.cast _ t)
          have h_t := t.isLt
          let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
          have hflat := GetFlatten.eq.Get.of.Eq_AddMul.fun (i := q) (j := r) (h_t := h_qr)
            (Function.transpose (Y.splitAt k'))
          simp only [GetElem.getElem] at hflat
          rw [hflat]
          simp only [Function.transpose]
          have hsplit := GetSplitAt.eq.Get_AddMul_ProdDrop.fun
            (s := s.rotate i) (d := k') (v := Y) (i := r) (j := q)
          simp only [GetElem.getElem] at hsplit
          rw [hsplit]
          dsimp only [Y]
          rw [GetCast.eq.Get.of.Eq.fun hY]
          simp at h_i
          have : NeZero i := ⟨by omega⟩
          have h_i : i < s.length := by omega
          have := Sub_Mod.eq.ModSub (m := s.length) (n := i) h_i
          have h_r := r.isLt
          simp at h_r
          have h_take := TakeRotate.eq.Drop s i
          have h_mod := Nat.mod_eq_of_lt h_i
          rw [h_mod] at h_take
          rw [h_take] at h_r
          have h_q := q.isLt
          simp at h_q
          have h_drop := DropRotate.eq.Take s i
          rw [h_mod] at h_drop
          rw [h_drop] at h_q
          have hflat2 := GetFlatten.eq.Get.of.Eq_AddMul.fun
            (i := ⟨r, by simp [h_mod, h_r]⟩)
            (j := ⟨q, by simpa [h_mod]⟩)
            (t := ↑r * ((s.rotate i).drop k').prod + ↑q)
            (h_t := by
              simp only [k']
              simp
              left
              rw [h_drop]
              rw [h_mod])
            (Function.transpose (Function.splitAt X.data (i % s.length)))
          simp only [GetElem.getElem] at hflat2
          change Function.flatten (Function.transpose (Function.splitAt X.data (i % s.length)))
            ⟨↑r * ((s.rotate i).drop k').prod + ↑q, _⟩ =
            X.data (Fin.cast _ t)
          rw [hflat2]
          simp only [Function.transpose]
          have hsplit2 := GetSplitAt.eq.Get_AddMul_ProdDrop.fun
            (s := s) (d := i % s.length) (v := X.data)
            (i := ⟨q, by simpa [h_mod]⟩) (j := ⟨r, by simpa [h_mod]⟩)
          simp only [GetElem.getElem] at hsplit2
          rw [hsplit2]
          simp at ⊢ h_qr
          rw [h_take] at h_qr
          change X.data ⟨↑q * (s.drop (i % s.length)).prod + ↑r, _⟩ =
            X.data ⟨↑t, _⟩
          simp [h_qr]
          simp [h_mod]
        ·
          rw [MulProdS.eq.ProdAppend]
          rw [← Rotate.eq.AppendDrop__Take]
          rw [EqRotateRotate.of.GeLength h]


-- created on 2025-10-18
-- updated on 2026-12-20
