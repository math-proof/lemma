import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.List.ProdTakeDropInsertIdx.eq.One
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Tensor.DataSum.as.FlattenMapSplitAtData
import Lemma.Tensor.DataUnsqueeze.as.Data
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.GetSum.eq.SumMapGet
import Lemma.Vector.SplitAt.eq.UnflattenCast
import Lemma.Vector.Sum.eq.Head.of.Eq_1
import Lemma.List.In_CartesianProduct.is.EqLengthS.et.All_LtGetS
import Lemma.Tensor.EqData0'0
open List Nat Set Tensor Vector


@[path]
private lemma main
  [AddZeroClass α]
-- given
  (X : Tensor α s)
  (i : ℕ) :
-- imply
  (X.unsqueeze i).sum i ≃ X := by
-- proof
  apply SEq.of.SEqDataS.Eq (by grind)
  erw [DataSum.eq.Cast_FlattenMapSplitAtData]
  unfold List.Vector.splitAt
  simp
  have h_prod : ((s.insertIdx i 1).take i).prod * ((s.insertIdx i 1).drop (i + 1)).prod = s.prod := by
    induction s generalizing i <;> cases i <;> simp_all [_root_.mul_assoc]
  apply Bool.SEqCast.of.SEq.Eq (by simp [h_prod])
  apply SEq.of.All_EqGetS.Eq.fin
  ·
    intro t
    have h_t := t.isLt
    have h_t : t < ((s.insertIdx i 1).take i).prod * (((s.insertIdx i 1).drop i).drop 1).prod := by
      grind
    let ⟨q, r, h_qr⟩ := Fin.Any_Eq_AddMul.Lt_Mul h_t
    let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
    rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
    simp
    rw [GetSum.eq.SumMapGet.fin]
    rw [DataUnsqueeze.eq.Cast_Data]
    simp
    rw [UnflattenCast.eq.SplitAt]
    rw [Sum.eq.Head.of.Eq_1 (ProdTakeDropInsertIdx.eq.One s i)]
    simp [GetElem.getElem]
    rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
    simp
    rw [GetUnflatten.eq.Get_AddMul.fin]
    simp
    rw [GetCast.eq.Get.of.Eq.fin (by simp [ProdInsertIdx.eq.Prod])]
    simp
    congr 1
    simp
    rw [h_qr]
    congr 1
    congr 1
    rw [Prod.eq.MulProdS (s := (s.insertIdx i 1).drop i) 1]
    simp [ProdTakeDropInsertIdx.eq.One]
  ·
    simp [h_prod]

@[path]
private lemma ndarray
  [AddZeroClass α]
-- given
  (X : NDArray α s)
  (i : ℕ) :
-- imply
  (X.unsqueeze i).sum i ≃ X := by
-- proof
  have hshape : (s.insertIdx i 1).eraseIdx i = s := by grind
  apply SEq.of.SEqDataS.Eq.ndarray hshape
  apply SEq.of.All_EqGetS.Eq.fun (congrArg List.prod hshape)
  intro j
  have hcast : ∀ {n m : ℕ} (h : n = m) (v : Fin n → α) (k : Fin m),
      cast (congrArg (fun n => Fin n → α) h) v k = v[Fin.cast h.symm k] := by
    intro n m h
    subst h
    intro v k
    rfl
  have hY : ∀ k : Fin (s.insertIdx i 1).prod,
      (X.unsqueeze i).data k = X.data (Fin.cast (ProdInsertIdx.eq.Prod s i) k) := by
    intro k
    rw [Unsqueeze.eq.TensorCast_Data.ndarray]
    dsimp only
    rw [hcast (ProdInsertIdx.eq.Prod s i).symm X.data k]
    rfl
  have size (t : List ℕ) (a : ℕ) :
    (t.take a).prod * ((t.drop a).drop 1).prod = (t.eraseIdx a).prod := by simp; grind
  have single {m n : ℕ} (hm : m = 1) (f : Fin m → Fin n → α) :
    (List.ofFn f).sum = f ⟨0, by omega⟩ := by
    subst m
    simp [List.ofFn_succ]
  simp only [GetElem.getElem]
  unfold NDArray.sum Function.sumAxis
  dsimp only
  rw [GetCast.eq.Get.of.Eq.fun (size (s.insertIdx i 1) i)]
  unfold Function.flatten Function.map
  dsimp only
  rw [single (ProdTakeDropInsertIdx.eq.One s i)]
  unfold Function.splitAt
  rw [hY]
  apply congrArg X.data
  apply Fin.ext
  simp [finProdFinEquiv, Fin.divNat, Fin.modNat]
  have h := List.prod_take_mul_prod_drop ((s.insertIdx i 1).drop i) 1
  rw [ProdTakeDropInsertIdx.eq.One, one_mul, List.drop_drop] at h
  rw [← h, Nat.mod_add_div]


-- created on 2026-07-22
-- updated on 2026-12-29
