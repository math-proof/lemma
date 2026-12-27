import Lemma.Finset.NeUnivEmpty.of.Gt_0
import Def.Data.Tensor.Prod
import Lemma.List.ProdDropInsertIdxEraseIdx.eq.ProdDrop.of.GtLength
import Lemma.List.InsertIdx.eq.Append_Cons.of.GeLength
import Lemma.List.TakeInsertIdxEraseIdx.eq.Take
import Lemma.Real.GtExp_0
import Lemma.Tensor.DataKeepdim.as.FlattenMapSplitAtCast_Data
import Lemma.Tensor.DataSelect.as.FlattenGetSliceSplitAtData
import Lemma.Tensor.DataSum.eq.Sum_DataSelect
import Lemma.Tensor.EqMulDiv.of.All_Ne_0
import Lemma.Tensor.Keepdim.eq.Cast.of.LeLength
import Lemma.Tensor.Softmax.eq.One.of.LeLength
import Lemma.Vector.GetRepeat.eq.Get_Mod.of.Lt_Mul
import Lemma.Vector.GetSum.eq.Sum_Get
import Def.Data.Tensor.Sum
open Exp Fin Finset List Nat Real Tensor Vector


@[path]
private lemma main
  [ExpPos α]
  [IsOrderedCancelAddMonoid α]
-- given
  (X : Tensor α s)
  (d : ℕ) :
-- imply
  exp X = X.softmax d * ((exp X).sum d).keepdim := by
-- proof
  if h_d : d < s.length then
    rw [Softmax.eq.DivExp_KeepdimSumExp]
    rw [@Tensor.EqMulDiv.of.All_Ne_0.fin]
    intro i
    simp [DataKeepdim.eq.Cast_FlattenMapSplitAtCast_Data (d := ⟨d, h_d⟩)]
    have h_prod : (((s.eraseIdx d).insertIdx d 1).take d).prod * (s[d] * (((s.eraseIdx d).insertIdx d 1).drop d).prod) = s.prod := by
      rw [ProdDropInsertIdxEraseIdx.eq.ProdDrop.of.GtLength h_d]
      rw [TakeInsertIdxEraseIdx.eq.Take]
      simp [Mul_ProdDrop_Add_1.eq.ProdDrop.of.GtLength h_d]
    rw [GetCast.eq.Get.of.Eq.fin h_prod]
    have h_i := i.isLt
    simp [← h_prod] at h_i
    let type := List.Vector
      (List.Vector α (s[d] * (((s.eraseIdx d).insertIdx d 1).drop d).prod))
      (((s.eraseIdx d).insertIdx d 1).take d).prod
    let ⟨q, r, h_qr⟩ := Any_EqAddMul.of.Lt_Mul h_i
    simp [← h_qr]
    simp [GetFlatten_AddMul.eq.Get.fin]
    rw [GetRepeat.eq.Get_Mod.of.Lt_Mul.fin]
    simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
    rw [GetCast.eq.Get.of.Eq.fin]
    ·
      simp
      rw [DataSum.eq.Sum_DataSelect (d := ⟨d, h_d⟩)]
      apply Ne.of.Gt
      rw [GetSum.eq.Sum_Get.fin]
      refine Finset.sum_pos ?_ (Finset.nonempty_iff_ne_empty.mpr (NeUnivEmpty.of.Gt_0 (by grind)))
      ·
        intro i _
        have h_i := i.isLt
        conv_rhs at h_i => simp
        rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
        rw [GetCast.eq.Get.of.Eq.fin]
        ·
          have h_q := q.isLt
          have h_r := r.isLt
          simp [ProdDropInsertIdxEraseIdx.eq.ProdDrop.of.GtLength h_d] at ⊢ h_r
          simp [TakeInsertIdxEraseIdx.eq.Take] at h_q
          have := GetFlatten_AddMul.eq.Get.fin
            (((exp X).data.splitAt (d + 1)).getSlice ⟨↑↑i, ↑(s.take (d + 1)).prod, ↑s[d]⟩)
            ⟨q, by rwa [LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp h_d h_i]⟩
            ⟨r % (s.drop (d + 1)).prod, by apply LtMod.of.Gt_0 (by grind)⟩
          simp at this
          rw [this]
          rw [GetGetSlice.eq.Get.of.GtGet.GtLength h_d h_i]
          simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          rw [DataExp.eq.ExpData]
          rw [GetExp.eq.ExpGet.fin]
          apply GtExp_0
        ·
          have := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp h_d h_i
          simp at this
          simp [this]
    ·
      simp [ProdInsertIdx.eq.Prod]
  else
    simp at h_d
    simp [Softmax.eq.One.of.LeLength h_d]
    rw [Sum.eq.Cast.of.LeLength h_d]
    simp [Keepdim.eq.Cast.of.LeLength h_d]

private lemma ndarray_cast_data
  {u v : List ℕ}
-- given
  (h_s : u = v)
  (P : NDArray α u = NDArray α v)
  (X : NDArray α u)
  (j : Fin v.prod) :
-- imply
  (cast P X).data j =
    X.data (Fin.cast (congrArg List.prod h_s).symm j) := by
-- proof
  rw [Subsingleton.elim P (congrArg (NDArray α) h_s)]
  cases h_s
  rfl

private lemma ndarray_cast_fun
  {u v : ℕ}
-- given
  (h_s : u = v)
  (P : (Fin u → α) = (Fin v → α))
  (f : Fin u → α)
  (j : Fin v) :
-- imply
  (cast P f) j = f ⟨j.val, by subst h_s; exact j.isLt⟩ := by
-- proof
  rw [Subsingleton.elim P (congrArg (fun k => Fin k → α) h_s)]
  cases h_s
  rfl

private lemma ndarray_go_nonneg
  [ExpPos α]
  [IsOrderedCancelAddMonoid α]
  {k : ℕ}
  {f : Fin k → α}
-- given
  (h_f : ∀ i : Fin k, f[i] ≥ 0) :
-- imply
  0 ≤ NDArray.sum.go k f := by
-- proof
  induction k generalizing f with
  | zero => exact le_rfl
  | succ k ih =>
    exact add_nonneg (h_f ⟨0, by omega⟩)
      (ih (f := fun i => f[⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩])
        (fun i => h_f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

private lemma ndarray_go_pos
  [ExpPos α]
  [IsOrderedCancelAddMonoid α]
  [NeZero (k : ℕ)]
  {f : Fin k → α}
-- given
  (h_f : ∀ i : Fin k, f[i] > 0) :
-- imply
  0 < NDArray.sum.go k f := by
-- proof
  have h_k : k > 0 := Nat.pos_of_ne_zero (NeZero.ne k)
  induction k generalizing f with
  | zero => exact absurd h_k (lt_irrefl 0)
  | succ k ih =>
    have htail : 0 ≤ NDArray.sum.go k (fun i => f[⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩]) :=
      ndarray_go_nonneg (f := fun i => f[⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩])
        (fun i => le_of_lt (h_f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
    have hhead : 0 < f[⟨0, by omega⟩] := h_f _
    simpa [NDArray.sum.go] using add_pos_of_pos_of_nonneg hhead htail

private lemma ndarray_keepdim_ne_zero
  [ExpPos α]
  [IsOrderedCancelAddMonoid α]
  {s : List ℕ}
  {d : ℕ}
-- given
  (X : NDArray α s)
  (h_d : d < s.length)
  (i : Fin s.prod) :
-- imply
  ((exp X).sum d).keepdim.data i ≠ 0 := by
-- proof
  have hsp_ne : s.prod ≠ 0 := Nat.ne_of_gt (by have := i.isLt; omega)
  set outer := (s.take d).prod with houter
  set axis := s[d] with haxis
  set suffix := (s.drop (d + 1)).prod with hsuffix
  have hP : s.prod = outer * (axis * suffix) := by
    rw [← s.take_append_drop d, List.drop_eq_getElem_cons h_d, List.prod_append_nat]
    rfl
  have haxis_pos : 0 < axis := by
    apply Nat.pos_of_ne_zero
    intro h0
    exact hsp_ne (List.prod_eq_zero (h0 ▸ List.getElem_mem h_d))
  have hsuffix_pos : 0 < suffix := by
    apply Nat.pos_of_ne_zero
    intro h0
    exact hsp_ne (List.prod_eq_zero (List.mem_of_mem_drop (List.prod_eq_zero_iff.mp h0)))
  have houter_pos : 0 < outer :=
    Nat.pos_of_ne_zero (fun h0 => hsp_ne (by rw [hP, h0, MulZeroClass.zero_mul]))
  have hprod : (s.eraseIdx d).prod = outer * suffix := by
    rw [List.eraseIdx_eq_take_drop_succ, List.prod_append_nat]
  set p := i.val / (axis * suffix) with hp
  set t := i.val % (axis * suffix) with ht
  set r := t % suffix with hr
  have hdmul_pos : 0 < axis * suffix := Nat.mul_pos haxis_pos hsuffix_pos
  have hr_lt : r < suffix := Nat.mod_lt _ hsuffix_pos
  have hi : i.val < outer * (axis * suffix) := hP ▸ i.isLt
  have hdiv_lt : p < outer := by
    rw [hp]
    exact (Nat.div_lt_iff_lt_mul hdmul_pos).mpr hi
  have hk_lt : p * suffix + r < (s.eraseIdx d).prod := by
    rw [hprod]
    calc
      _ < p * suffix + suffix := Nat.add_lt_add_left hr_lt _
      _ = (p + 1) * suffix := by rw [Nat.succ_mul]
      _ ≤ outer * suffix := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hdiv_lt)
  let k : Fin (s.eraseIdx d).prod := ⟨p * suffix + r, hk_lt⟩
  let Y := exp X
  let C := Y.sum d
  let w := (s.eraseIdx d).insertIdx d (1 : ℕ)
  have hdw : d < w.length := GtLengthInsertIdxEraseIdx.of.GtLength h_d 1
  let dw : Fin w.length := ⟨d, hdw⟩
  have hwd : w[dw] = 1 := List.getElem_insertIdx_self hdw
  let u := w.set d (s[d] * w[dw])
  have hs : u = s := by
    dsimp only [u]
    rw [hwd, Nat.mul_one]
    exact EqSetInsertIdxEraseIdx.of.GtLength h_d 1
  have he0 : (s.eraseIdx d).prod ≠ 0 := by
    rw [hprod]
    exact Nat.mul_ne_zero (Nat.ne_of_gt houter_pos) (Nat.ne_of_gt hsuffix_pos)
  have hB : (C.keepdim (dim := d) : NDArray α s).data i = C.data k := by
    unfold NDArray.keepdim
    rw [dite_eq_left h_d]
    rw [ndarray_cast_data hs]
    simp only [NDArray.repeat]
    rw [ndarray_cast_fun
      (ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength dw.isLt s[d]).symm]
    simp only [Function.flatten, Function.repeat, Function.replicate, Function.splitAt,
      NDArray.unsqueeze, NDArray.reshape, dite_eq_right he0]
    have hlen_e : d ≤ (s.eraseIdx d).length := by
      have hle : (s.eraseIdx d).length = s.length - 1 := by
        simp [List.length_eraseIdx]
        omega
      omega
    have hwi : w = s.take d ++ 1 :: s.drop (d + 1) := by
      show (s.eraseIdx d).insertIdx d 1 = s.take d ++ 1 :: s.drop (d + 1)
      rw [InsertIdx.eq.Append_Cons.of.GeLength hlen_e 1]
      rw [TakeEraseIdx.eq.Take.of.Ge (by simp)]
      rw [DropEraseIdx.eq.Drop.of.Le (by rfl)]
    have hD : (((s.eraseIdx d).insertIdx d 1).drop d).prod = suffix := by
      rw [show (s.eraseIdx d).insertIdx d 1 = s.take d ++ 1 :: s.drop (d + 1) from hwi]
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt h_d)]
      exact hsuffix.symm
    congr 1
    apply Fin.ext
    simp [hD, hprod, finProdFinEquiv, Fin.val_cast]
    rw [haxis.symm]
    have hr2 : i.val % suffix = r := by
      rw [hr, ht]
      exact (Nat.mod_mod_of_dvd i.val (dvd_mul_left suffix axis)).symm
    rw [hr2, ← hp]
    have hcomm : r + suffix * p = p * suffix + r := by ring
    rw [hcomm]
    have hk_lt' : p * suffix + r < outer * suffix := hprod ▸ hk_lt
    rw [Nat.mod_eq_of_lt hk_lt']
  have hsuf_ne : (s.drop (d + 1)).prod ≠ 0 := fun h =>
    Nat.ne_of_gt hsuffix_pos (hsuffix ▸ h)
  have hC : 0 < C.data k := by
    simp only [C, NDArray.sum, dite_eq_left h_d, dite_eq_right hsuf_ne]
    have : NeZero s[d] := ⟨Nat.ne_of_gt (haxis ▸ haxis_pos)⟩
    apply ndarray_go_pos
    ·
      intro a
      rw [DataExp.eq.ExpData.ndarray]
      exact GtExp_0 _
  rw [hB]
  exact ne_of_gt hC

@[path]
private lemma ndarray
  [ExpPos α]
  [IsOrderedCancelAddMonoid α]
-- given
  (X : NDArray α s)
  (d : ℕ) :
-- imply
  exp X = X.softmax d * ((exp X).sum d).keepdim := by
-- proof
  if h_d : d < s.length then
    rw [Softmax.eq.DivExp_KeepdimSumExp.ndarray]
    exact (EqMulDiv.of.All_Ne_0.ndarray
      (B := ((exp X).sum d).keepdim)
      (fun i => ndarray_keepdim_ne_zero X h_d i) (exp X)).symm
  else
    have h_d' : s.length ≤ d := by omega
    rw [Softmax.eq.One.of.LeLength.ndarray h_d' X]
    rw [Sum.eq.Cast.of.LeLength.ndarray h_d']
    simp [Keepdim.eq.Cast.of.LeLength.ndarray h_d']


-- created on 2021-12-14
-- updated on 2026-12-27
