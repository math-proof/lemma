import Lemma.List.Ne_Nil.is.GtLength_0
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.Tensor.Tensor_AppendRotate_1Drop.Nat
import Def.Tensor.Tensor_Swap_SubLength_2Sub_1
import Lemma.Fin.Any_Eq_AddMul.Lt_Mul
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.List.EqRotate_1.of.LeLength_1
import Lemma.Vector.GetTranspose.eq.Get
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.EqFlattenSplitAt
import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Vector.Get
open List Vector Bool Tensor Fin


/--
attribute generated:
- [path](?lemma=Tensor.SEqPermuteHead_1)
- [comm](?lemma=Tensor.SEq_PermuteHead_1)
-/
@[path, comm]
private lemma main
-- given
  (X : Tensor α s) :
-- imply
  X.permuteHead 1 ≃ X := by
-- proof
  if h_s : s = [] then
    subst h_s
    unfold Tensor.permuteHead
    apply SEq.of.SEqDataS.Eq (by simp)
    simp
    apply SEq.of.All_EqGetS.Eq (by simp)
    intro t
    fin_cases t
    simp only [GetElem.getElem]
    erw [GetFlatten.eq.Get.of.Eq_AddMul.fin (j := ⟨0, by simp⟩) (i := ⟨0, by simp⟩) (by simp)]
    unfold Tensor.rotate
    simp [Get]
    simp only [GetElem.getElem]
    erw [GetFlatten.eq.Get.of.Eq_AddMul.fin (j := ⟨0, by simp⟩) (i := ⟨0, by simp⟩) (by simp)]
    rw [GetTranspose.eq.Get.fin]
    repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
    simp
  else
    have h_s := GtLength_0.of.Ne_Nil h_s
    have h_length : (s.take 1).length = 1 := by
      simp
      omega
    unfold Tensor.permuteHead
    apply SEq.of.SEqDataS.Eq
    ·
      rw [EqRotate_1.of.LeLength_1 (by simp)]
      apply EqAppendTake__Drop
    ·
      simp
      apply SEqCast.of.SEq.Eq (by simp)
      apply SEq.of.All_EqGetS.Eq
      ·
        intro t
        have h_t := t.isLt
        let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
        have h_r := r.isLt
        simp at h_r
        have h_q := q.isLt
        simp [EqRotate_1.of.LeLength_1] at h_q
        simp [GetFlatten.eq.Get.of.Eq_AddMul h_qr]
        simp at h_t
        unfold Tensor.rotate
        simp [GetElem.getElem]
        rw [GetCast.eq.Get.of.Eq.fin]
        ·
          rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (j := ⟨0, by simp [h_length]⟩) (i := ⟨q, by simpa [h_length]⟩) (t := q) (by simp [h_length])]
          rw [GetTranspose.eq.Get.fin]
          repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          simp at h_qr
          simp
          simp [h_qr]
        ·
          simp [h_length]
          simp [EqRotate_1.of.LeLength_1]
      ·
        rw [EqRotate_1.of.LeLength_1 (by simp)]
        rw [MulProdS.eq.ProdAppend]
        rw [EqAppendTake__Drop]

private lemma hcastEvalN
  {m p : ℕ}
-- given
  (h : m = p)
  (v : Fin m → β)
  (j : Fin p) :
-- imply
  cast (congrArg (fun k => Fin k → β) h) v j = v[j.cast h.symm] := by
-- proof
  subst h
  rfl

private lemma rotNilData
-- given
  (Y : NDArray β []) :
-- imply
  (Y.rotate 1).data = Y.data := by
-- proof
  funext t
  fin_cases t
  simp only [NDArray.rotate]
  erw [hcastEvalN (by simp)]
  unfold Function.flatten Function.splitAt
  apply congrArg Y.data
  apply Fin.ext
  simp [finProdFinEquiv, Fin.divNat, Fin.modNat]

private lemma flattenRotSingle
  {k a : ℕ}
-- given
  (Y : NDArray (Fin k → α) [a]) :
-- imply
  @SEq ℕ (fun q => Fin q → α) _ _ (Function.flatten (Y.rotate 1).data) (Function.flatten Y.data) := by
-- proof
  have hshape : ([a] : List ℕ).rotate 1 = [a] := by simp
  have hprod : (([a] : List ℕ).rotate 1).prod * k = ([a] : List ℕ).prod * k := by
    rw [hshape]
  refine Vector.SEq.of.All_EqGetS.Eq.fun
    (α := α) (n := (([a] : List ℕ).rotate 1).prod * k) (m := ([a] : List ℕ).prod * k)
    (a := Function.flatten (Y.rotate 1).data) (b := Function.flatten Y.data) hprod ?_
  intro i
  have h_i := i.isLt
  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_i
  have hgetL := GetFlatten.eq.Get.of.Eq_AddMul.fun
    (v := (Y.rotate 1).data) (t := i.val) (i := q) (j := r) h_qr
  simp only [GetElem.getElem] at hgetL ⊢
  erw [hgetL]
  have hqp : (([a] : List ℕ).rotate 1).prod = ([a] : List ℕ).prod := by rw [hshape]
  let q' : Fin ([a] : List ℕ).prod := q.cast hqp
  have hival : (Fin.cast hprod i).val = q'.val * k + r.val := by
    simpa [q', Fin.cast] using h_qr
  have hgetR := GetFlatten.eq.Get.of.Eq_AddMul.fun
    (v := Y.data) (t := (Fin.cast hprod i).val) (i := q') (j := r) hival
  simp only [GetElem.getElem] at hgetR
  erw [hgetR]
  have htakeProd : (([a] : List ℕ).take (1 % ([a] : List ℕ).length)).prod = 1 := by simp
  have hdropProd : (([a] : List ℕ).drop (1 % ([a] : List ℕ).length)).prod = a := by simp
  simp only [NDArray.rotate, _root_.cast_cast]
  unfold Function.transpose Function.flatten Function.splitAt
  erw [hcastEvalN (by simp)]
  apply congrArg (fun z : Fin ([a] : List ℕ).prod => Y.data z r)
  apply Fin.ext
  change q.val / ([a].take (1 % ([a] : List ℕ).length)).prod + ([a].drop (1 % ([a] : List ℕ).length)).prod * (q.val % ([a].take (1 % ([a] : List ℕ).length)).prod) = q'.val
  have hdiv : q.val / ([a].take (1 % ([a] : List ℕ).length)).prod = q.val := by
    rw [htakeProd]
    exact Nat.div_one _
  have hmodx : q.val % ([a].take (1 % ([a] : List ℕ).length)).prod = 0 := by
    rw [htakeProd]
    exact Nat.mod_one _
  rw [hdiv, hmodx, hdropProd, Nat.mul_zero, Nat.add_zero]
  rfl

@[path, comm]
private lemma ndarray
-- given
  (X : NDArray α s) :
-- imply
  X.permuteHead 1 ≃ X := by
-- proof
  cases s with
  | nil =>
    let R : NDArray (Fin 1 → α) [] := ⟨Function.splitAt X.data 1⟩
    apply SEq.of.SEqDataS.Eq.ndarray (by simp)
    simp only [NDArray.permuteHead]
    apply SEqCast.of.SEq.Eq (Vector := fun k => Fin k → α) (by simp)
    change @SEq ℕ (fun k => Fin k → α) _ _ (Function.flatten (R.rotate 1).data) X.data
    rw [rotNilData]
    exact EqFlattenSplitAt.fun X.data 1
  | cons a u =>
    let R : NDArray (Fin u.prod → α) [a] := ⟨Function.splitAt X.data 1⟩
    apply SEq.of.SEqDataS.Eq.ndarray (by simp [EqRotate_1.of.LeLength_1])
    simp only [NDArray.permuteHead]
    apply SEqCast.of.SEq.Eq (Vector := fun k => Fin k → α) (by simp)
    change @SEq ℕ (fun k => Fin k → α) _ _ (Function.flatten (R.rotate 1).data) X.data
    exact (flattenRotSingle R).trans (EqFlattenSplitAt.fun X.data 1)


-- created on 2025-10-20
-- updated on 2026-12-17
