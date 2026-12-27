import Lemma.Tensor.GetDot.eq.DotGet
import Lemma.Tensor.GetDot.eq.DotGetS
import Lemma.Tensor.EqGetT
import Lemma.Tensor.Sum_0.eq.Sum_Get
import Instance.Data.Vector.Basic.Dot
open Fin Tensor Vector
set_option maxHeartbeats 625000


/--
attribute generated:
- [path](?lemma=Tensor.GetDot.eq.Sum_MulGetS)
- [fin](?lemma=Tensor.GetDot.eq.Sum_MulGetS)
-/
@[path, fin]
private lemma main
  [Mul α] [AddCommMonoid α]
-- given
  (A : Tensor α [m, l])
  (B : Tensor α [l, n])
  (i : Fin m)
  (j : Fin n) :
-- imply
  (A ⬝ᵥ B)[i, j] = ∑ k : Fin l, id (α := Tensor α []) A[i][k] * id (α := Tensor α []) B[k][j] := by
-- proof
  rw [GetDot.eq.DotGetS]
  have := Dot.eq.SumMul__0 A[i] Bᵀ[j]
  conv_lhs => erw [this]
  rw [Sum_0.eq.Sum_Get]
  congr
  funext k
  simp [GetElem.getElem]
  conv_lhs => erw [@Tensor.GetMul.eq.MulGetS.fin]
  have h := EqGetT.fin B k j
  have := congrArg (fun x => (A.get i).get k * x) h
  simp [HMul.hMul] at ⊢ this
  erw [this]
  apply Eq.of.EqDataS
  simp
  ext t
  fin_cases t
  simp
  erw [DataMul.eq.MulDataS]
  rw [Vector.Head.eq.Get_0.fin]
  erw [Vector.GetMul.eq.MulGetS.fin]
  congr 1
  erw [GetMap.eq.UFnGet.fin]
  rfl

@[path]
private lemma ndarray
  [Mul α] [AddCommMonoid α]
-- given
  (A : NDArray α [m, l])
  (B : NDArray α [l, n])
  (i : Fin m)
  (j : Fin n) :
-- imply
  (A ⬝ᵥ B)[i][j] = ∑ k : Fin l, id (α := NDArray α []) A[i][k] * id (α := NDArray α []) B[k][j] := by
-- proof
  rw [GetDot.eq.DotGetS.ndarray]
  let Ai : NDArray α [l] := A[i]
  let Bj : NDArray α [l] := B.T[j]
  have := Dot.eq.SumMul__0.ndarray Ai Bj
  erw [this]
  rw [Sum_0.eq.Sum_Get.ndarray]
  apply Finset.sum_congr rfl
  intro k _
  apply (GetMul.eq.MulGetS.ndarray Ai Bj k).trans
  apply congrArg NDArray.mk
  funext t
  have ht := EqGetT.ndarray B k j
  simp only [id, Ai, Bj, HMul.hMul]
  simp [GetElem.getElem] at ht
  simp [GetElem.getElem, ht]
  congr 2
  apply Fin.ext
  have hp : [l].tail.prod = 1 := by simp
  have : t.val < 1 := hp ▸ t.isLt
  omega

@[path, fin]
private lemma une
  [Mul α] [AddCommMonoid α]
-- given
  (A : Tensor α [l])
  (B : Tensor α [l, n])
  (j : Fin n) :
-- imply
  (A ⬝ᵥ B)[j]'(by simp [matmul_shape, Tensor.length]) = ∑ k : Fin l, id (α := Tensor α []) A[k] * id (α := Tensor α []) B[k][j] := by
-- proof
  have h := Dot.eq.GetDotUnsqueeze_0 A B
  simp [GetElem.getElem]
  apply (Get.of.Eq.fin h ⟨j, by grind⟩).trans
  have h' := main (A.unsqueeze 0) B ⟨0, by simp⟩ j
  simp [GetElem.getElem] at h' ⊢
  conv_lhs => erw [h']
  apply Finset.sum_congr rfl
  intro k _
  erw [EqGetUnsqueeze_0.fin]

@[path]
private lemma ndarray_une
  [Mul α] [AddCommMonoid α]
-- given
  (A : NDArray α [l])
  (B : NDArray α [l, n])
  (j : Fin n) :
-- imply
  (A ⬝ᵥ B)[j]'(by simp [matmul_shape, NDArray.length]) = ∑ k : Fin l, id (α := NDArray α []) A[k] * id (α := NDArray α []) B[k][j] := by
-- proof
  have h := Dot.eq.GetDotUnsqueeze_0.ndarray A B
  simp [GetElem.getElem]
  apply (Get.of.Eq.ndarray h j).trans
  have h' := ndarray (A.unsqueeze 0) B ⟨0, by simp⟩ j
  simp [GetElem.getElem] at h' ⊢
  conv_lhs => erw [h']
  apply Finset.sum_congr rfl
  intro k _
  have hu : (A.unsqueeze 0).get ⟨0, by simp [NDArray.length]⟩ = A :=
    EqGetUnsqueeze_0.ndarray A
  simp [id]
  erw [hu]

@[path, fin]
private lemma mv
  [Mul α] [AddCommMonoid α]
-- given
  (A : Tensor α [m, l])
  (B : Tensor α [l])
  (i : Fin m) :
-- imply
  (A ⬝ᵥ B)[i]'(by simp [matmul_shape, Tensor.length]) = ∑ k : Fin l, id (α := Tensor α []) A[i][k] * id (α := Tensor α []) B[k] := by
-- proof
  simp [GetElem.getElem]
  have h := GetDot.eq.DotGet.une.fin A B i
  simp at h
  erw [h]
  have hsum := Dot.eq.SumMul__0 (A.get i) B
  erw [hsum]
  rw [Sum_0.eq.Sum_Get]
  apply Finset.sum_congr rfl
  intro k _
  simp [id, GetElem.getElem]
  conv_lhs => erw [@Tensor.GetMul.eq.MulGetS.fin]
  simp [HMul.hMul]
  apply Eq.of.EqDataS
  simp
  ext t
  fin_cases t
  simp
  erw [DataMul.eq.MulDataS]
  rw [Vector.Head.eq.Get_0.fin]
  erw [Vector.GetMul.eq.MulGetS.fin]
  congr 1
  erw [GetMap.eq.UFnGet.fin]
  congr 1

@[path]
private lemma ndarray_mv
  [Mul α] [AddCommMonoid α]
-- given
  (A : NDArray α [m, l])
  (B : NDArray α [l])
  (i : Fin m) :
-- imply
  (A ⬝ᵥ B)[i]'(by simp [matmul_shape, NDArray.length]) = ∑ k : Fin l, id (α := NDArray α []) A[i][k] * id (α := NDArray α []) B[k] := by
-- proof
  have h := GetDot.eq.DotGet.ndarray_une A B i
  erw [h]
  have hsum := Dot.eq.SumMul__0.ndarray A[i] B
  erw [hsum]
  rw [Sum_0.eq.Sum_Get.ndarray]
  apply Finset.sum_congr rfl
  intro k _
  apply (GetMul.eq.MulGetS.ndarray A[i] B k).trans
  simp only [id]
  apply congrArg NDArray.mk
  funext u
  simp only [HMul.hMul]
  congr 1
  apply congrArg B[k].data
  apply Fin.ext
  have hp : [l].tail.prod = 1 := by simp
  have : u.val < 1 := hp ▸ u.isLt
  omega


-- created on 2026-07-31
-- updated on 2026-12-28
