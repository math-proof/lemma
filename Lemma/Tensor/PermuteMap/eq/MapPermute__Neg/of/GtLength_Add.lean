import Lemma.Bool.SEq.is.EqCast.of.Eq
import Lemma.List.Rotate_SubLength_1.eq.Cons_DropLast.of.GtLength_0
import Lemma.Tensor.GetMap.eq.MapGet
import Lemma.Tensor.GetPermute__Neg.as.Permute__Neg_Get.of.GtGet_0.LtAdd_1Length
import Lemma.Tensor.MapCast.as.Map.of.Eq
import Lemma.Tensor.PermuteTailMap.eq.MapPermuteTail
import Lemma.Tensor.SEqPermuteS.of.SEq.Eq.Eq.GtLength
open Bool List Nat Tensor Vector Fin


/--
attribute generated:
- [path](?lemma=Tensor.PermuteMap.eq.MapPermute__Neg.of.GtLength_Add)
- [comm](?lemma=Tensor.MapPermute__Neg.eq.PermuteMap.of.GtLength_Add)
-/
@[path, comm]
private lemma main
  {i d : ℕ}
-- given
  (h_i : i + d < s.length)
  (X : Tensor α s)
  (f : α → β) :
-- imply
  (X.map f).permute ⟨i + d, h_i⟩ (-d) ≃ (X.permute ⟨i + d, h_i⟩ (-d)).map f := by
-- proof
  induction i generalizing s X d with
  | zero =>
    have h_toNat := ToNatSub_Neg.eq.Add_1 d
    rw [@Tensor.Permute.eq.Ite]
    simp
    have h_min : (d + 1) ⊓ s.length - 1 = d := by omega
    split_ifs with h_d h_d_neg h_d_end
    ·
      subst h_d
      apply (SEqPermute (i := ⟨0, h_i⟩) (s := s) (α := β) (X.map f)).trans
      apply SEq.symm
      apply MapCast.as.Map.of.Eq (Eq_Permute ⟨0, h_i⟩) (X := X) (f := f)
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
      apply SEq.of.Eq
      rw [MapCast.eq.Cast_Map.of.Eq h_permute]
      rw [PermuteTailMap.eq.MapPermuteTail]
    ·
      simp [@Tensor.Permute.eq.Ite]
      split_ifs
      apply SEq.of.Eq
      apply Eq.of.EqDataS
      simp [Tensor.map]
      apply EqCast.of.SEq.Eq
      ·
        simp only [h_toNat]
        simp [Permute__Neg.eq.Append_AppendRotateDropTake, h_min]
      ·
        rw [SplitAtMap.eq.MapSplitAt]
        rw [TensorMap.eq.MapTensor]
        rw [PermuteTailMap.eq.MapPermuteTail]
        rw [DataMap.eq.MapData]
        rw [FlattenMap.eq.MapFlatten]
        symm
        apply Vector.MapCast.as.Map.of.Eq
        simp only [h_toNat]
        simp [Permute__Neg.eq.Append_AppendRotateDropTake, h_min]
  | succ i ih =>
    apply SEq.of.Eq
    apply Eq.of.All_EqGetS.GtLength_0 (h := by simp; omega)
    intro t
    have h_t := t.isLt
    simp [GetPermute__Neg.eq.Get_0.of.Gt (by simp) (d := d) (s := s) (i := ⟨i + 1 + d, h_i⟩)] at h_t
    have h_all := GetPermute__Neg.as.Permute__Neg_Get.of.GtGet_0.LtAdd_1Length (s := s) (i := i + d) (k := t) (by grind) h_t (d := d) (α := α) (by grind)
    have h_X := h_all X
    have := SEqPermuteS.of.SEq.Eq.Eq.GtLength (s := s) (i := i + d + 1) (i' := i + 1 + d) (d := -d) (d' := -d) (by omega) (by omega) (by omega) (by rfl) (A := X)
    have := SEqGetS.of.SEq.GtLength.fin (i := t) (by rwa [LengthPermute__Neg.eq.Get_0.of.Gt (by simp)]) this
    have h_X := this.symm.trans h_X
    have h_X_map := GetPermute__Neg.as.Permute__Neg_Get.of.GtGet_0.LtAdd_1Length (s := s) (i := i + d) (k := t) (by grind) h_t (d := d) (α := β) (by grind) (X.map f)
    have := SEqPermuteS.of.SEq.Eq.Eq.GtLength (s := s) (i := i + d + 1) (i' := i + 1 + d) (d := -d) (d' := -d) (by omega) (by omega) (by omega) (by rfl) (A := X.map f)
    have := SEqGetS.of.SEq.GtLength.fin (i := t) (by rwa [LengthPermute__Neg.eq.Get_0.of.Gt (by simp)]) this
    have h_X_map := this.symm.trans h_X_map
    apply Eq.of.SEq
    refine h_X_map.trans ?_
    conv_lhs => erw [GetMap.eq.MapGet.fin (i := ⟨t, by grind⟩)]
    refine (ih (s := s.tail) (by grind) (X.get ⟨t, by grind⟩)).trans ?_
    conv_rhs => erw [GetMap.eq.MapGet.fin (i := ⟨t, by grind⟩)]
    conv_lhs => rw [← SEq.cast h_X]
    apply MapCast.as.Map.of.Eq h_X.1

@[path, comm]
private lemma ndarray
  {i d : ℕ}
-- given
  (h_i : i + d < s.length)
  (X : NDArray α s)
  (f : α → β) :
-- imply
  (X.map f).permute ⟨i + d, h_i⟩ (-d) ≃ (X.permute ⟨i + d, h_i⟩ (-d)).map f := by
-- proof
  induction i generalizing s X d with
  | zero =>
    have h_toNat := ToNatSub_Neg.eq.Add_1 d
    rw [@Permute.eq.Ite.ndarray]
    simp
    have h_min : (d + 1) ⊓ s.length - 1 = d := by omega
    split_ifs with h_d h_d_neg h_d_end
    ·
      subst h_d
      apply (SEqPermute.ndarray (i := ⟨0, h_i⟩) (s := s) (α := β) (X.map f)).trans
      apply SEq.symm
      apply MapCast.as.Map.of.Eq.ndarray (Eq_Permute ⟨0, h_i⟩) (X := X) (f := f)
    · omega
    ·
      simp [@Permute.eq.Ite.ndarray]
      split_ifs
      have h_permute : s.take (s.length - (1 - -(d : ℤ)).toNat) ++ (s.drop (s.length - (1 - -(d : ℤ)).toNat)).rotate ((1 - -(d : ℤ)).toNat ⊓ s.length - 1) = s.permute ⟨0 + d, h_i⟩ (-(d : ℤ)) := by
        simp only [h_toNat]
        simp [h_min]
        rw [Permute__Neg.eq.Cons_EraseIdx]
        simp [show (s.length - (d + 1)) = 0 by omega]
        simp [h_d_end]
        apply Rotate_SubLength_1.eq.Cons_DropLast.of.GtLength_0
        omega
      apply SEq.of.Eq
      rw [MapCast.eq.Cast_Map.of.Eq.ndarray h_permute]
      rw [PermuteTailMap.eq.MapPermuteTail.ndarray]
    ·
      simp [@Permute.eq.Ite.ndarray]
      split_ifs
      apply SEq.of.Eq
      cases X with
      | mk data =>
        apply congrArg NDArray.mk
        simp only [NDArray.map]
        let k := 0 + d + 1
        let r := (1 - -(d : ℤ)).toNat
        let Y : NDArray (Fin (s.drop k).prod → α) (s.take k) := ⟨Function.splitAt data k⟩
        let g (row : Fin (s.drop k).prod → α) : (Fin (s.drop k).prod → β) := row.map f
        have hpt : (Y.map g).permuteTail r = (Y.permuteTail r).map g :=
          PermuteTailMap.eq.MapPermuteTail.ndarray Y r g
        change cast _ (Function.flatten ((Y.map g).permuteTail r).data) =
          Function.map (cast _ (Function.flatten (Y.permuteTail r).data)) f
        rw [hpt]
        simp only [NDArray.map]
        have hflatten {m n : ℕ} (v : Fin m → Fin n → α) :
          Function.flatten (fun i => Function.map (v i) f) = Function.map (Function.flatten v) f := by
          funext i
          rfl
        have hcast {m n : ℕ} (h : m = n) (v : Fin m → α) :
          Function.map (cast (congrArg (fun k => Fin k → α) h) v) f =
            cast (congrArg (fun k => Fin k → β) h) (Function.map v f) := by
          cases h
          rfl
        dsimp only [g]
        rw [hflatten]
        symm
        apply hcast
        dsimp only [k, r]
        simp only [h_toNat]
        simp [Permute__Neg.eq.Append_AppendRotateDropTake, h_min]
  | succ i ih =>
    apply SEq.of.Eq
    apply Eq.of.All_EqGetS.GtLength_0.ndarray (h := by simp; omega)
    intro t
    have h_t := t.isLt
    simp [GetPermute__Neg.eq.Get_0.of.Gt (by simp) (d := d) (s := s) (i := ⟨i + 1 + d, h_i⟩)] at h_t
    have h_all := GetPermute__Neg.as.Permute__Neg_Get.of.GtGet_0.LtAdd_1Length.ndarray (s := s) (i := i + d) (k := t) (by grind) h_t (d := d) (α := α) (by grind)
    have h_X := h_all X
    have h_perm := SEqPermuteS.of.SEq.Eq.Eq.GtLength.ndarray (s := s) (i := i + d + 1) (i' := i + 1 + d) (d := -d) (d' := -d) (by omega) (by omega) (by omega) (by rfl) (A := X)
    have h_get := SEqGetS.of.SEq.GtLength.ndarray (i := t) (by rwa [LengthPermute__Neg.eq.Get_0.of.Gt.ndarray (by simp) X]) h_perm
    have h_X := h_get.symm.trans h_X
    have h_all_map := GetPermute__Neg.as.Permute__Neg_Get.of.GtGet_0.LtAdd_1Length.ndarray (s := s) (i := i + d) (k := t) (by grind) h_t (d := d) (α := β) (by grind) (X.map f)
    have h_perm_map := SEqPermuteS.of.SEq.Eq.Eq.GtLength.ndarray (s := s) (i := i + d + 1) (i' := i + 1 + d) (d := -d) (d' := -d) (by omega) (by omega) (by omega) (by rfl) (A := X.map f)
    have h_get_map := SEqGetS.of.SEq.GtLength.ndarray (i := t) (by rwa [LengthPermute__Neg.eq.Get_0.of.Gt.ndarray (by simp) (X.map f)]) h_perm_map
    have h_X_map := h_get_map.symm.trans h_all_map
    apply Eq.of.SEq
    refine h_X_map.trans ?_
    have h_get_l : (X.map f).get ⟨t, by grind⟩ = (X.get ⟨t, by grind⟩).map f :=
      GetMap.eq.MapGet.ndarray (X := X) (f := f) (i := ⟨t, by grind⟩)
    conv_lhs => rw [h_get_l]
    refine (ih (s := s.tail) (by grind) (X.get ⟨t, by grind⟩)).trans ?_
    have h_get_r : (NDArray.map f (X.permute ⟨i + 1 + d, by omega⟩ (-d))).get ⟨t, by grind⟩ =
        ((X.permute ⟨i + 1 + d, by omega⟩ (-d)).get ⟨t, by grind⟩).map f :=
      GetMap.eq.MapGet.ndarray (X := X.permute ⟨i + 1 + d, by omega⟩ (-d)) (f := f) (i := ⟨t, by grind⟩)
    conv_rhs => rw [h_get_r]
    conv_lhs => rw [← SEq.cast h_X]
    apply MapCast.as.Map.of.Eq.ndarray h_X.1


-- created on 2026-08-07
-- updated on 2026-12-23
