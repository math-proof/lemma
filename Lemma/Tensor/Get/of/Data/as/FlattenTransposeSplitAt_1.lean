import Instance.Data.Tensor.Tensor
import Lemma.Bool.EqCastS.of.SEq.Eq
import Lemma.Vector.GetCast_Map.eq.UFnGet.of.Eq.Lt
import Lemma.Vector.Get.of.Eq_FlattenTransposeSplitAt_1
import Lemma.Vector.GetVal.eq.Get
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Vector Tensor Bool
set_option maxHeartbeats 200000


@[path]
private lemma main
  {X : Tensor α [m, n]}
  {X' : Tensor α [n, m]}
-- given
  (i : Fin m)
  (j : Fin n)
  (h : X'.data ≃ (X.data.splitAt 1).transpose.flatten) :
-- imply
  X'[j, i] = X[i, j] := by
-- proof
  cases X with
  | mk v =>
    cases X' with
    | mk v' =>
      simp at h
      have h := Get.of.Eq_FlattenTransposeSplitAt_1 h i j
      simp [GetElem.getElem]
      unfold Tensor.get
      unfold Tensor.toVector
      simp [GetElem.getElem]
      repeat erw [GetCast_Map.eq.UFnGet.of.Eq.Lt.fin (by simp_all) (by simp_all)]
      apply Eq.of.EqDataS
      simp
      apply EqCastS.of.SEq.Eq (by simp)
      repeat erw [GetSplitAt_1.eq.GetUnflatten.fin]
      repeat erw [Vector.GetVal.eq.Get.fin]
      repeat erw [GetSplitAt_1.eq.GetUnflatten.fin]
      apply SEq.of.All_EqGetS.Eq.fin (by simp)
      intro t
      repeat erw [GetUnflatten.eq.Get_AddMul.fin]
      repeat erw [Get]
      fin_cases t
      simpa [GetElem.getElem]

@[path]
private lemma ndarray
  {X : NDArray α [m, n]}
  {X' : NDArray α [n, m]}
-- given
  (i : Fin m)
  (j : Fin n)
  (h : SEq (Vector := fun k => Fin k → α) X'.data
    (Function.flatten fun j i => Function.splitAt X.data 1 i j)) :
-- imply
  X'[j][i] = X[i][j] := by
-- proof
  have h_eq : X'.data = Function.flatten (fun j i => Function.splitAt X.data 1 i j) :=
    eq_of_heq h.2
  apply congrArg NDArray.mk
  funext k
  fin_cases k
  change X'.data ⟨j.val * m + i.val, _⟩ = X.data ⟨i.val * n + j.val, _⟩
  rw [h_eq]
  have hlt : j.val * m + i.val < n * m := by
    calc
      j.val * m + i.val < j.val * m + m := Nat.add_lt_add_left i.isLt _
      _ = (j.val + 1) * m := (Nat.succ_mul _ _).symm
      _ ≤ n * m := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)
  have hidx : (⟨j.val * m + i.val, hlt⟩ : Fin (n * m)) = finProdFinEquiv (j, i) := by
    apply Fin.ext
    simp [finProdFinEquiv]
    ac_rfl
  conv_lhs => rw [hidx]
  rw [Function.flatten]
  simp only [Equiv.symm_apply_apply]
  simp only [Function.splitAt]
  apply congrArg X.data
  apply Fin.ext
  simp only [Fin.val_mk]
  ac_rfl


-- created on 2025-07-18
-- updated on 2026-12-05
