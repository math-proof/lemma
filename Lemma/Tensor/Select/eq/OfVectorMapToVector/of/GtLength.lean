import Lemma.Bool.EqCast.of.SEq
import Lemma.Nat.Div.eq.AddMulDiv_Mul
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Tensor.DataOfVector.eq.FlattenMapData
import Lemma.Tensor.DataGet.eq.GetUnflattenData
import Lemma.Tensor.GetToVector.eq.Get
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetGetSlice.eq.Get.of.GtGet.GtLength
import Lemma.Vector.GetMap.eq.UFnGet.of.Lt
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Bool Fin List Nat Tensor Vector Set
set_option maxHeartbeats 400000


@[path]
private lemma main
  {d : ℕ}
-- given
  (h : s.length > d)
  (X : Tensor α (n :: s))
  (i : Fin s[d]) :
-- imply
  X.select ⟨d + 1, by grind⟩ ⟨i, by grind⟩ = Tensor.OfVector (X.toVector.map (·.select ⟨d, h⟩ ⟨i, by grind⟩)) := by
-- proof
  apply Eq.of.EqDataS
  conv_lhs => unfold Tensor.select; simp
  apply EqCast.of.SEq
  rw [DataOfVector.eq.FlattenMapData]
  apply SEq.of.All_EqGetS.Eq.fin
  ·
    intro t
    have h_d : d + 1 < (n :: s).length := by grind
    let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul t.isLt
    let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
    rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
    erw [GetGetSlice.eq.Get.of.GtGet.GtLength h_d i.isLt]
    simp only [GetElem.getElem]
    erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
    have h_t : t < (n :: s).headD 1 * (s.eraseIdx d).prod := by grind [t.isLt, MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp (s := n :: s) (d := d + 1) h_d i.isLt]
    let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_t
    let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
    erw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
    erw [GetMap.eq.UFnGet.of.Lt.fin (by grind)]
    erw [GetMap.eq.UFnGet.of.Lt.fin (by grind)]
    erw [GetToVector.eq.Get.fin (i := ⟨q', by simpa only [Tensor.length, List.headD_cons] using q'.isLt⟩)]
    unfold Tensor.select
    simp
    erw [DataGet.eq.GetUnflattenData.fin (X := X)]
    erw [GetCast.eq.Get.of.Eq.fin (MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp h i.isLt) (i := ⟨r', by grind⟩)]
    simp
    have h_r : r' < (⟨↑↑i, ↑(s.take (d + 1)).prod, ↑s[d]⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod := by
      apply Nat.lt_of_lt_of_eq r'.isLt
      apply ProdEraseIdx.eq.MulLengthSlice.of.GtGet.GtLength.simp h i.isLt
    let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r
    let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
    erw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₐrₐ]
    erw [GetGetSlice.eq.Get.of.GtGet.GtLength (by grind) (by grind)]
    erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
    erw [GetUnflatten.eq.Get_AddMul.fin]
    congr 1
    simp only [h_qₐ_div, h_rₐ_mod]
    simp [h_r'_mod, h_r_mod]
    rw [Add_Add.eq.AddAdd]
    simp [Nat.add_mul, Nat.mul_assoc]
    grind [AddMulDiv_Mul.eq.Div, ProdDrop.eq.Mul_ProdDrop_Add_1.of.GtLength h, Prod.eq.MulProdS s (d + 1), ProdTake_Add_1.eq.MulProdTake.of.GtLength h]
  ·
    apply MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp (s := n :: s) (by grind) i.isLt

@[path]
private lemma ndarray
  {d : ℕ}
-- given
  (h : s.length > d)
  (X : NDArray α (n :: s))
  (i : Fin s[d]) :
-- imply
  X.select ⟨d + 1, by grind⟩ ⟨i, by grind⟩ = NDArray.OfVector (fun j : Fin n => (X.toVector j).select ⟨d, h⟩ ⟨i, by grind⟩) := by
-- proof
  apply congrArg NDArray.mk
  funext k
  simp only [NDArray.select, GetElem.getElem, List.get_cons_succ, List.tail_cons]
  have h_d : d + 1 < (n :: s).length := by grind
  rw [GetCast.eq.Get.of.Eq.fun (MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp (s := n :: s) (d := d + 1) (i := i.val) h_d i.isLt)]
  conv_rhs => dsimp only [Function.flatten, Function.map, finProdFinEquiv, Equiv.symm, Equiv.coe_fn_mk, Fin.divNat, Fin.modNat]
  rw [GetCast.eq.Get.of.Eq.fun (MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp (s := s) (d := d) (i := i.val) h i.isLt)]
  set t := Fin.cast (ProdEraseIdx.eq.MulLengthSlice.of.GtGet.GtLength.simp (s := n :: s) (d := d + 1) (i := i.val) h_d i.isLt) k
  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul t.isLt
  have hflatten : Function.flatten (Function.getSliceFin (Function.splitAt X.data (d + 1 + 1)) ⟨i.val, ((n :: s).take (d + 1 + 1)).prod, (n :: s)[d + 1]⟩) t =
      (Function.getSliceFin (Function.splitAt X.data (d + 1 + 1)) ⟨i.val, ((n :: s).take (d + 1 + 1)).prod, (n :: s)[d + 1]⟩) q r := by
    change (Function.flatten (Function.getSliceFin (Function.splitAt X.data (d + 1 + 1)) ⟨i.val, ((n :: s).take (d + 1 + 1)).prod, (n :: s)[d + 1]⟩))[t] = _
    exact GetFlatten.eq.Get.of.Eq_AddMul.fun (i := q) (j := r) (h_t := h_qr) _
  erw [hflatten]
  change (Function.getSliceFin (Function.splitAt X.data (d + 1 + 1)) ⟨i.val, ((n :: s).take (d + 1 + 1)).prod, (n :: s)[d + 1]⟩)[q] r = _
  rw [GetGetSlice.eq.Get.of.GtGet.GtLength.fun (s := n :: s) (d := d + 1) (j := i.val) h_d i.isLt]
  have hlen : (⟨i.val, ((n :: s).take (d + 1 + 1)).prod, (n :: s)[d + 1]⟩ : Slice).length ((n :: s).take (d + 1 + 1)).prod = ((n :: s).take (d + 1)).prod :=
    LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp h_d i.isLt
  have hidx : q.val * (n :: s)[d + 1] + i.val < ((n :: s).take (d + 1 + 1)).prod := calc
    _ < ((n :: s).take (d + 1)).prod * (n :: s)[d + 1] :=
      AddMul.lt.Mul (m := ((n :: s).take (d + 1)).prod) (n := (n :: s)[d + 1])
        ⟨q.val, by simpa only [hlen] using q.isLt⟩ ⟨i.val, i.isLt⟩
    _ = ((n :: s).take (d + 1 + 1)).prod := (List.prod_take_succ (n :: s) (d + 1) h_d).symm
  change (Function.splitAt X.data (d + 1 + 1))[(⟨q.val * (n :: s)[d + 1] + i.val, hidx⟩ : Fin ((n :: s).take (d + 1 + 1)).prod)][r] = _
  rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fun]
  have hk : k.val < n * (s.eraseIdx d).prod := by simpa using k.isLt
  have hpM : 0 < (s.eraseIdx d).prod := by
    obtain hM | hM := Nat.eq_zero_or_pos (s.eraseIdx d).prod
    ·
      rw [hM, Nat.mul_zero] at hk
      omega
    · exact hM
  have hq' : k.val / (s.eraseIdx d).prod < (n :: s).headD 1 := by
    show k.val / (s.eraseIdx d).prod < n
    exact (Nat.div_lt_iff_lt_mul hpM).mpr hk
  let q' : Fin ((n :: s).headD 1) := ⟨k.val / (s.eraseIdx d).prod, hq'⟩
  let r' : Fin (s.eraseIdx d).prod := ⟨k.val % (s.eraseIdx d).prod, Nat.mod_lt _ hpM⟩
  let r'' : Fin ((⟨i.val, (s.take (d + 1)).prod, s[d]⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod) :=
    Fin.cast (ProdEraseIdx.eq.MulLengthSlice.of.GtGet.GtLength.simp (s := s) (d := d) (i := i.val) h i.isLt) r'
  let Y : NDArray α s := X.toVector q'
  change _ = Function.flatten (Function.getSliceFin (Function.splitAt Y.data (d + 1))
      ⟨i.val, (s.take (d + 1)).prod, s.get ⟨d, h⟩⟩) r''
  let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul r''.isLt
  have hflatten2 : Function.flatten (Function.getSliceFin (Function.splitAt Y.data (d + 1)) ⟨i.val, (s.take (d + 1)).prod, s.get ⟨d, h⟩⟩) r'' =
      (Function.getSliceFin (Function.splitAt Y.data (d + 1)) ⟨i.val, (s.take (d + 1)).prod, s.get ⟨d, h⟩⟩) qₐ rₐ := by
    change (Function.flatten (Function.getSliceFin (Function.splitAt Y.data (d + 1)) ⟨i.val, (s.take (d + 1)).prod, s.get ⟨d, h⟩⟩))[r''] = _
    exact GetFlatten.eq.Get.of.Eq_AddMul.fun (i := qₐ) (j := rₐ) (h_t := h_qₐrₐ) _
  erw [hflatten2]
  change _ = (Function.getSliceFin (Function.splitAt Y.data (d + 1)) ⟨i.val, (s.take (d + 1)).prod, s.get ⟨d, h⟩⟩)[qₐ] rₐ
  erw [GetGetSlice.eq.Get.of.GtGet.GtLength.fun (s := s) (d := d) (j := i.val) h i.isLt]
  have hlen2 : (⟨i.val, (s.take (d + 1)).prod, s[d]⟩ : Slice).length (s.take (d + 1)).prod = (s.take d).prod :=
    LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp h i.isLt
  have hidx2 : qₐ.val * s[d] + i.val < (s.take (d + 1)).prod := calc
    _ < (s.take d).prod * s[d] :=
      AddMul.lt.Mul (m := (s.take d).prod) (n := s[d])
        ⟨qₐ.val, by simpa only [hlen2] using qₐ.isLt⟩ ⟨i.val, i.isLt⟩
    _ = (s.take (d + 1)).prod := (List.prod_take_succ s d h).symm
  change _ = (Function.splitAt Y.data (d + 1))[(⟨qₐ.val * s[d] + i.val, hidx2⟩ : Fin (s.take (d + 1)).prod)][rₐ]
  rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fun]
  simp only [Y, NDArray.toVector, GetElem.getElem]
  apply congrArg X.data
  apply Fin.ext
  have hget1 : (n :: s).get ⟨d + 1, h_d⟩ = s.get ⟨d, h⟩ := by
    simp only [List.get_cons_succ]
  have hdrop1 : ((n :: s).drop (d + 1 + 1)).prod = (s.drop (d + 1)).prod := rfl
  have hM : (s.eraseIdx d).prod = (s.take d).prod * (s.drop (d + 1)).prod := ProdEraseIdx.eq.MulProdS s d
  have hsprod : s.prod = (s.take d).prod * s.get ⟨d, h⟩ * (s.drop (d + 1)).prod := by
    rw [← List.prod_take_mul_prod_drop s (d + 1), List.prod_take_succ s d h]
    rfl
  have hk_eq : k.val = q'.val * (s.eraseIdx d).prod + r'.val := by
    have h := (Nat.div_add_mod k.val (s.eraseIdx d).prod).symm
    rwa [Nat.mul_comm] at h
  have h1 : t.val = q.val * (s.drop (d + 1)).prod + r.val := by
    simpa only [hdrop1] using h_qr
  have h2 : t.val = q'.val * (s.eraseIdx d).prod + r'.val := by
    rwa [show t.val = k.val from rfl]
  have h3 : r'.val = qₐ.val * (s.drop (d + 1)).prod + rₐ.val := by
    have hr''val : r''.val = r'.val := rfl
    rwa [hr''val] at h_qₐrₐ
  have heq : q.val * (s.drop (d + 1)).prod + r.val = (q'.val * (s.take d).prod + qₐ.val) * (s.drop (d + 1)).prod + rₐ.val := by
    rw [← h1, h2, h3, hM]
    ring
  have hNpos : 0 < (s.drop (d + 1)).prod := by
    have h : 0 < ((n :: s).drop (d + 1 + 1)).prod := by
      have := r.isLt
      omega
    simpa only [hdrop1] using h
  have hr_eq : r.val = rₐ.val := by
    have hr_lt : r.val < (s.drop (d + 1)).prod := by simpa only [hdrop1] using r.isLt
    have h := congrArg (· % (s.drop (d + 1)).prod) heq
    rw [Nat.add_comm (q.val * (s.drop (d + 1)).prod)] at h
    rw [Nat.add_comm ((q'.val * (s.take d).prod + qₐ.val) * (s.drop (d + 1)).prod)] at h
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt rₐ.isLt] at h
    exact h
  have hq_eq : q.val = q'.val * (s.take d).prod + qₐ.val :=
    Nat.mul_right_cancel hNpos (by omega)
  simp only [hget1, hdrop1, hr_eq, hq_eq, hsprod]
  ring


-- created on 2026-07-23
-- updated on 2026-12-28
