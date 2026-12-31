import Def.Tensor.Tensor_Rotate.Nat
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Tensor.SEqPermuteHead_0
import Lemma.Tensor.SEqPermuteHead_1
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.Tensor.Tensor_AppendRotate_1Drop.Nat
import Def.Tensor.Tensor_Swap_SubLength_2Sub_1
import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Lemma.Vector.FlattenCast.as.Flatten.of.Eq.Eq
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Fin.Any_Eq_AddMul.Lt_Mul
import Lemma.Vector.GetTranspose.eq.Get
import Lemma.Nat.Eq.Eq.of.AddMul.Lt.Lt
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop.of.Lt_ProdTake.Lt_ProdDrop
open Tensor Bool List Vector Nat Fin Set


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h : s.length ≤ n)
  (X : Tensor α s) :
-- imply
  X.permuteHead n ≃ X.rotate 1 := by
-- proof
  simp [Tensor.permuteHead, Tensor.rotate]
  have h_take := EqTake.of.LeLength h
  have h_drop := EqDrop.LeLength h
  have h_rotate := Rotate.eq.AppendDrop__Take s 1
  apply SEq.of.SEqDataS.Eq
  ·
    simp [h_take, h_drop]
  ·
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      simp
    ·
      simp [h_rotate]
    ·
      rw [FlattenCast.eq.Cast_Flatten.of.Eq.Eq _ rfl]
      ·
        apply SEqCast.of.SEq.Eq
        ·
          simp [h_take, h_drop, h_rotate]
        ·
          apply SEq.of.All_EqGetS.Eq
          ·
            intro t
            have h_t := t.isLt
            simp [h_take, h_drop] at h_t
            let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
            simp [GetFlatten.eq.Get.of.Eq_AddMul.val h_qr]
            have h_t : t < ((s.take n).drop (1 % (s.take n).length)).prod * ((s.take n).take (1 % (s.take n).length)).prod * (s.drop n).prod := by
              simpa [h_take, h_drop]
            let ⟨t', z, h_tz⟩ := Any_Eq_AddMul.Lt_Mul h_t
            rw [GetFlatten.eq.Get.of.Eq_AddMul.val h_tz]
            have h_z := z.isLt
            simp [h_drop] at h_z
            simp [h_z] at ⊢ h_tz
            simp [h_drop] at h_tz
            have h_t' := t'.isLt
            let ⟨q', r', h_qr'⟩ := Any_Eq_AddMul.Lt_Mul h_t'
            rw [GetFlatten.eq.Get.of.Eq_AddMul.val h_qr']
            repeat rw [GetTranspose.eq.Get.val, GetSplitAt.eq.Get_AddMul_ProdDrop.val]
            have h_eq := (h_tz.trans h_qr').symm.trans h_qr
            simp [h_take] at h_eq
            have h_r' := r'.isLt
            simp [h_take] at h_r'
            have h_r := r.isLt
            let ⟨h_i, h_j⟩ := Eq.Eq.of.AddMul.Lt.Lt h_r h_r' h_eq
            simp [h_i, h_j, h_take]
            rw [GetSplitAt.eq.Get_AddMul_ProdDrop.of.Lt_ProdTake.Lt_ProdDrop]
            simp [h_drop]
          ·
            simp [h_take, h_drop]
      ·
        simp [h_take, h_rotate]

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (h : s.length ≤ n)
  (X : NDArray α s) :
-- imply
  X.permuteHead n ≃ X.rotate 1 := by
-- proof
  have hcastEval {m p : ℕ} (h : m = p) (v : Fin m → α) (j : Fin p) :
    cast (congrArg (fun k => Fin k → α) h) v j = v (j.cast h.symm) := by
    subst h
    rfl
  cases n with
  | zero =>
    have hs : s = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    subst s
    apply (Tensor.SEqPermuteHead_0.ndarray X).trans
    symm
    apply SEq.of.SEqDataS.Eq.ndarray (by simp)
    apply Vector.SEq.of.All_EqGetS.Eq.fun (by simp)
    intro t
    fin_cases t
    simp only [NDArray.rotate, GetElem.getElem]
    erw [hcastEval (by simp)]
    unfold Function.flatten Function.splitAt
    apply congrArg X.data
    apply Fin.ext
    simp [finProdFinEquiv, Fin.divNat, Fin.modNat]
  | succ n =>
    cases n with
    | zero =>
      have hs : s = [] ∨ ∃ a, s = [a] := by
        cases s with
        | nil => exact Or.inl rfl
        | cons a t =>
          have ht : t = [] := by
            have : t.length = 0 := by simpa using h
            exact List.length_eq_zero_iff.mp this
          subst t
          exact Or.inr ⟨a, rfl⟩
      obtain rfl | ⟨a, rfl⟩ := hs
      ·
        apply (Tensor.SEqPermuteHead_1.ndarray X).trans
        symm
        apply SEq.of.SEqDataS.Eq.ndarray (by simp)
        apply Vector.SEq.of.All_EqGetS.Eq.fun (by simp)
        intro t
        fin_cases t
        simp only [NDArray.rotate, GetElem.getElem]
        erw [hcastEval (by simp)]
        unfold Function.flatten Function.splitAt
        apply congrArg X.data
        apply Fin.ext
        simp [finProdFinEquiv, Fin.divNat, Fin.modNat]
      ·
        have hshape : ([a] : List ℕ).rotate 1 = [a] := by simp
        apply (Tensor.SEqPermuteHead_1.ndarray X).trans
        symm
        apply SEq.of.SEqDataS.Eq.ndarray hshape
        apply Vector.SEq.of.All_EqGetS.Eq.fun (by simp)
        intro t
        have ht : t.val < a := by simpa [hshape] using t.isLt
        let tR : Fin ([a].rotate 1).prod := ⟨t.val, t.isLt⟩
        let t' : Fin a := ⟨t.val, ht⟩
        have ht' : t = tR := Fin.ext rfl
        rw [ht']
        have htakeProd : ([a].take (1 % [a].length)).prod = 1 := by simp
        have hdropProd : ([a].drop (1 % [a].length)).prod = a := by simp
        simp only [NDArray.rotate, GetElem.getElem, _root_.cast_cast]
        unfold Function.transpose Function.flatten Function.splitAt
        erw [hcastEval (by simp)]
        apply congrArg X.data
        apply Fin.ext
        change t'.val / ([a].take (1 % [a].length)).prod + ([a].drop (1 % [a].length)).prod * (t'.val % ([a].take (1 % [a].length)).prod) = (Fin.cast (by simp) tR).val
        have hdiv : t'.val / ([a].take (1 % [a].length)).prod = t'.val := by
          rw [htakeProd]
          exact Nat.div_one _
        have hmodx : t'.val % ([a].take (1 % [a].length)).prod = 0 := by
          rw [htakeProd]
          exact Nat.mod_one _
        rw [hdiv, hmodx, hdropProd, Nat.mul_zero, Nat.add_zero]
        rfl
    | succ n =>
      have h : s.length ≤ n + 2 := h
      simp only [NDArray.permuteHead]
      simp [NDArray.rotate]
      have h_take := EqTake.of.LeLength h
      have h_drop := EqDrop.LeLength h
      have h_rotate := Rotate.eq.AppendDrop__Take s 1
      apply (SEq.is.SEqDataS.of.Eq.ndarray
        (s := (s.take (n + 2)).rotate 1 ++ s.drop (n + 2)) (s' := s.rotate 1) _).mpr
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
      ·
        simp
      ·
        simp [h_rotate]
      ·
        rw [FlattenCast.eq.Cast_Flatten.of.Eq.Eq.fun _ rfl]
        ·
          apply SEqCast.of.SEq.Eq
          ·
            simp [h_take, h_drop, h_rotate]
          ·
            have h_shape :
              ((s.take (n + 2)).drop (1 % (s.take (n + 2)).length)).prod * ((s.take (n + 2)).take (1 % (s.take (n + 2)).length)).prod * (s.drop (n + 2)).prod =
              (s.drop (1 % s.length)).prod * (s.take (1 % s.length)).prod := by
              simp [h_take, h_drop]
            apply SEq.of.All_EqGetS.Eq.fun h_shape
            intro t
            have h_t := t.isLt
            simp [h_take, h_drop] at h_t
            let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
            have hgetR := GetFlatten.eq.Get.of.Eq_AddMul.fun
              (v := fun j i => Function.splitAt X.data (1 % s.length) i j)
              (t := (Fin.cast h_shape t).val) (i := q) (j := r) h_qr
            simp only [GetElem.getElem] at hgetR ⊢
            erw [hgetR]
            have h_t : t < ((s.take (n + 2)).drop (1 % (s.take (n + 2)).length)).prod * ((s.take (n + 2)).take (1 % (s.take (n + 2)).length)).prod * (s.drop (n + 2)).prod := by
              simpa [h_take, h_drop]
            let ⟨t', z, h_tz⟩ := Any_Eq_AddMul.Lt_Mul h_t
            have hgetL := GetFlatten.eq.Get.of.Eq_AddMul.fun
              (v := fun t' z => (Function.flatten (fun j i =>
                Function.splitAt (Function.splitAt X.data (n + 2))
                  (1 % (s.take (n + 2)).length) i j) t') z) h_tz
            simp only [GetElem.getElem] at hgetL
            apply Eq.trans hgetL
            have h_z := z.isLt
            simp [h_drop] at h_z
            simp [h_z] at ⊢ h_tz
            simp [h_drop] at h_tz
            have h_t' := t'.isLt
            let ⟨q', r', h_qr'⟩ := Any_Eq_AddMul.Lt_Mul h_t'
            have hgetL' := GetFlatten.eq.Get.of.Eq_AddMul.fun
              (v := fun j i => Function.splitAt (Function.splitAt X.data (n + 2))
                (1 % (s.take (n + 2)).length) i j) h_qr'
            simp only [GetElem.getElem] at hgetL' ⊢
            rw [hgetL']
            have hsplit := GetSplitAt.eq.Get_AddMul_ProdDrop.fun
              (v := Function.splitAt X.data (n + 2)) (d := 1 % (s.take (n + 2)).length) r' q'
            simp only [GetElem.getElem] at hsplit
            rw [hsplit]
            have h_eq := (h_tz.trans h_qr').symm.trans h_qr
            simp [h_take] at h_eq
            have h_r' := r'.isLt
            simp [h_take] at h_r'
            have h_r := r.isLt
            let ⟨h_i, h_j⟩ := Eq.Eq.of.AddMul.Lt.Lt h_r h_r' h_eq
            simp [h_i, h_j, h_take]
            have hlast := GetSplitAt.eq.Get_AddMul_ProdDrop.fun
              (v := X.data) (d := 1 % s.length) r q
            simp only [GetElem.getElem] at hlast
            rw [hlast]
            unfold Function.splitAt
            apply congrArg X.data
            apply Fin.ext
            simp [h_drop]
        ·
          simp [h_take, h_rotate]
      · simp [h_take, h_drop, h_rotate]


-- created on 2025-10-17
-- updated on 2026-12-17
