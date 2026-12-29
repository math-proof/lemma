import Lemma.Bool.EqCast.of.SEq
import Lemma.Nat.Div.eq.AddMulDiv_Mul
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Tensor.DataOfVector.eq.FlattenMapData
import Lemma.Tensor.DataGet.eq.GetUnflattenData
import Lemma.Tensor.GetToVector.eq.Get
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.GetSum.eq.SumMapGet
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Vector.MapMap.eq.Map_Comp
open Bool Fin List Nat Tensor Vector


@[path]
private lemma main
  [Add α] [Zero α]
-- given
  (X : Tensor α (n :: s))
  (d : ℕ) :
-- imply
  X.sum (d + 1) = Tensor.OfVector (X.toVector.map (·.sum d)) := by
-- proof
  unfold Tensor.sum
  apply Eq.of.EqDataS
  simp
  apply EqCast.of.SEq
  rw [DataOfVector.eq.FlattenMapData]
  erw [MapMap.eq.Map_Comp]
  conv_rhs =>
    arg 1
    arg 1
    ext x
    simp
  apply SEq.of.All_EqGetS.Eq.fin
  ·
    intro t
    have h_t := t.isLt
    let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
    let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
    rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
    simp at h_t
    simp only [MulMul.eq.Mul_Mul] at h_t
    rw [MulProdS.eq.ProdEraseIdx] at h_t
    let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_t
    let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
    rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
    erw [GetMap.eq.UFnGet.fin]
    conv_rhs => erw [GetMap.eq.UFnGet.fin]
    rw [GetCast.eq.Get.of.Eq.fin (by simp; grind)]
    have h_r' := r'.isLt
    simp only [ProdEraseIdx.eq.MulProdS] at h_r'
    simp only [Drop_Add.eq.DropDrop] at h_r'
    let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r'
    let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
    rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₐrₐ]
    simp
    erw [GetSum.eq.SumMapGet.fin]
    erw [GetSum.eq.SumMapGet.fin]
    congr 1
    simp [h_r'_mod] at h_rₐ_mod
    simp at h_r_mod
    simp [ProdEraseIdx.eq.MulProdS] at h_rₐ_mod
    have h_rₐ := h_rₐ_mod.trans h_r_mod.symm
    have h_rₐ := Eq_Fin.of.EqVal h_rₐ
    simp [h_rₐ]
    congr 1
    congr 1
    erw [GetToVector.eq.Get.fin]
    ext j
    repeat erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
    simp
    rw [DataGet.eq.GetUnflattenData.fin]
    erw [GetUnflatten.eq.Get_AddMul.fin]
    simp
    congr 1
    simp
    rw [Add_Add.eq.AddAdd]
    congr 1
    rw [Prod.eq.MulProdS s d]
    rw [Mul_Mul.eq.MulMul]
    rw [AddMulS.eq.MulAdd]
    congr 1
    simp only [h_q'_div, h_qₐ_div, h_q_div, h_r'_mod]
    simp [ProdEraseIdx.eq.MulProdS]
    apply Div.eq.AddMulDiv_Mul
  ·
    rw [MulMul.eq.Mul_Mul]
    congr 1
    simp
    grind

@[path]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (X : NDArray α (n :: s))
  (d : ℕ) :
-- imply
  X.sum (d + 1) = NDArray.OfVector (fun j : Fin n => (X.toVector j).sum d) := by
-- proof
  apply congrArg NDArray.mk
  funext k
  change (X.sum (d + 1)).data k = (NDArray.OfVector (fun j : Fin n => (X.toVector j).sum d)).data k
  rw [NDArray.sum.eq_1]
  simp only [NDArray.OfVector, Function.flatten, Function.map, finProdFinEquiv, Equiv.symm, Equiv.coe_fn_mk, Fin.divNat, Fin.modNat]
  if hd : d < s.length then
    rw [dite_eq_left (by simp [hd] : d + 1 < (n :: s).length)]
    rw [NDArray.sum.eq_1]
    rw [dite_eq_left (by simp [List.tail_cons, hd] : d < (n :: s).tail.length)]
    dsimp only
    simp only [NDArray.toVector]
    if hs : ((n :: s).tail.drop (d + 1)).prod = 0 then
      rw [dite_eq_left (show ((n :: s).drop (d + 1 + 1)).prod = 0 from hs), dite_eq_left hs]
    else
      rw [dite_eq_right (show ¬((n :: s).drop (d + 1 + 1)).prod = 0 from hs),
        dite_eq_right hs]
      have hlen : d + 1 < (n :: s).length := by simp [hd]
      apply congrArg (NDArray.sum.go ((n :: s)[d + 1]'hlen))
      funext a
      apply congrArg X.data
      apply Fin.ext
      simp only [Fin.val_cast]
      set x : ℕ := (a : ℕ)
      have hM : ((n :: s).tail.eraseIdx d).prod = (s.eraseIdx d).prod := rfl
      have hS : ((n :: s).drop (d + 1 + 1)).prod = (s.drop (d + 1)).prod := rfl
      have hS' : ((n :: s).tail.drop (d + 1)).prod = (s.drop (d + 1)).prod := rfl
      have hAeq : (n :: s)[d + 1]'hlen = (n :: s).tail[d] := rfl
      simp only [hM, hS, hS', ← hAeq]
      have hSpos : 0 < (s.drop (d + 1)).prod := Nat.pos_of_ne_zero (by simpa [List.tail_cons] using hs)
      have hM_eq : (s.eraseIdx d).prod = (s.take d).prod * (s.drop (d + 1)).prod :=
        ProdEraseIdx.eq.MulProdS s d
      have hP : s.prod = (s.take d).prod * (n :: s)[d + 1]'hlen * (s.drop (d + 1)).prod := by
        rw [← List.prod_take_mul_prod_drop s d, List.drop_eq_getElem_cons hd]
        simp only [List.prod_cons, List.getElem_cons_succ]
        rw [Nat.mul_assoc]
      set q : ℕ := (k : ℕ) / (s.eraseIdx d).prod
      set r : ℕ := (k : ℕ) % (s.eraseIdx d).prod
      set p : ℕ := r / (s.drop (d + 1)).prod
      set suf : ℕ := r % (s.drop (d + 1)).prod
      have hsuf_lt : suf < (s.drop (d + 1)).prod := r.mod_lt hSpos
      have h1 : (s.eraseIdx d).prod * q + r = (k : ℕ) :=
        (k : ℕ).div_add_mod (s.eraseIdx d).prod
      have h2 : (s.drop (d + 1)).prod * p + suf = r :=
        r.div_add_mod (s.drop (d + 1)).prod
      have hk_eq : (k : ℕ) =
          (q * (s.take d).prod + p) * (s.drop (d + 1)).prod + suf :=
        calc
          _ = (s.eraseIdx d).prod * q + r := h1.symm
          _ = (s.take d).prod * (s.drop (d + 1)).prod * q + ((s.drop (d + 1)).prod * p + suf) := by
            rw [hM_eq, h2]
          _ = (q * (s.take d).prod + p) * (s.drop (d + 1)).prod + suf := by ring
      have hdiv : (k : ℕ) / (s.drop (d + 1)).prod = q * (s.take d).prod + p := by
        rw [hk_eq, Nat.add_comm, Nat.add_mul_div_right _ _ hSpos,
          Nat.div_eq_of_lt hsuf_lt, _root_.zero_add]
      have hmod : (k : ℕ) % (s.drop (d + 1)).prod = suf := by
        rw [hk_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsuf_lt]
      rw [hdiv, hmod, hP]
      ring
  else
    rw [dite_eq_right (by simp [hd] : ¬ d + 1 < (n :: s).length)]
    rw [NDArray.sum.eq_1]
    rw [dite_eq_right (by simp [List.tail_cons, hd] : ¬ d < (n :: s).tail.length)]
    dsimp only
    simp only [NDArray.toVector]
    have herase : s.eraseIdx d = s := List.eraseIdx_of_length_le (Nat.le_of_not_lt hd)
    have herase' : (n :: s).eraseIdx (d + 1) = n :: s := by
      rw [List.eraseIdx_cons_succ, herase]
    have hMval : ((n :: s).tail.eraseIdx d).prod = s.prod := by
      simp [List.tail_cons, herase]
    have hprod : ((n :: s).eraseIdx (d + 1)).prod = n * s.prod := by
      rw [herase']
      rfl
    if hs0 : s.prod = 0 then
      have hk : (k : ℕ) < n * s.prod := Nat.lt_of_lt_of_le k.isLt (Nat.le_of_eq hprod)
      simp [hs0] at hk
    else
      simp only [hMval, Fin.val_cast]
      apply congrArg (fun y : α => y + 0)
      apply congrArg X.data
      apply Fin.ext
      simp only [Fin.val_cast]
      have h := (k : ℕ).div_add_mod s.prod
      rw [Nat.mul_comm] at h
      omega


-- created on 2025-06-27
-- updated on 2026-12-28
