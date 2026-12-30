import Lemma.Vector.GetCast.eq.Get.of.Eq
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
  have size (t : List ℕ) (a : ℕ) :
    (t.take a).prod * ((t.drop a).drop 1).prod = (t.eraseIdx a).prod := by simp; grind
  unfold NDArray.OfVector NDArray.sum Function.sumAxis
  dsimp only [Function.flatten, Function.map, List.tail_cons, NDArray.toVector]
  rw [GetCast.eq.Get.of.Eq.fun (size (n :: s) (d + 1)), GetCast.eq.Get.of.Eq.fun (size s d)]
  unfold Function.flatten Function.map
  have eval_sum {m : ℕ} (rows : List (Fin m → α)) (j : Fin m) :
    rows.sum j = (rows.map (· j)).sum := by
    induction rows with
    | nil => rfl
    | cons row rows ih => simp [ih]
  dsimp only
  erw [eval_sum, eval_sum, List.map_ofFn, List.map_ofFn]
  apply congrArg List.sum
  apply congrArg List.ofFn
  funext a
  apply congrArg X.data
  apply Fin.ext
  simp only [finProdFinEquiv, Equiv.symm, Equiv.coe_fn_mk,
    Fin.divNat, Fin.modNat, Fin.val_cast, List.drop_succ_cons]
  let b := ((s.drop d).drop 1).prod
  let q := k.val / (s.eraseIdx d).prod
  let r := k.val % (s.eraseIdx d).prod
  have hk : k.val = r + b * ((s.take d).prod * q) := by
    rw [← Nat.mul_assoc, Nat.mul_comm b, size]
    exact (Nat.mod_add_div _ _).symm
  have hb : 0 < b := by
    by_contra! h
    have ht := k.isLt
    change k.val < n * (s.eraseIdx d).prod at ht
    rw [← size s d, show ((s.drop d).drop 1).prod = 0 from Nat.eq_zero_of_le_zero h] at ht
    simp at ht
  have hd : k.val / b = r / b + (s.take d).prod * q := by
    conv_lhs => rw [hk, Nat.add_mul_div_left _ _ hb]
  have hm : k.val % b = r % b := by
    conv_lhs => rw [hk, Nat.add_mul_mod_self_left]
  rw [hd, hm]
  change r % b + b * a.val + (s.drop d).prod * (r / b + (s.take d).prod * q) =
    q * s.prod + (r % b + b * a.val + (s.drop d).prod * (r / b))
  rw [← List.prod_take_mul_prod_drop s d]
  ring


-- created on 2025-06-27
-- updated on 2026-12-29
