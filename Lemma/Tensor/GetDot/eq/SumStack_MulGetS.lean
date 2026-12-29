import Lemma.Tensor.Dot.eq.GetDotUnsqueeze_0
import Lemma.Tensor.GetDot.eq.DotGetS
import Lemma.Tensor.EqGetT
import Lemma.Tensor.Sum_0.eq.SumStack_Get
import Lemma.Tensor.SumStack.of.All_Eq
import Lemma.Tensor.Mul
open Tensor
set_option maxHeartbeats 625000


/--
attribute generated:
- [path](?lemma=Tensor.GetDot.eq.SumStack_MulGetS)
- [fin](?lemma=Tensor.GetDot.eq.SumStack_MulGetS.fin)
-/
@[path, fin]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (A : Tensor α [m, l])
  (B : Tensor α [l, n])
  (i : Fin m)
  (j : Fin n) :
-- imply
  (A ⬝ᵥ B)[i, j] = ∑ k < l, id (α := Tensor α []) A[i][k] * id (α := Tensor α []) B[k][j] := by
-- proof
  rw [GetDot.eq.DotGetS]
  let Ai : Tensor α [l] := A[i]
  let Bj : Tensor α [l] := Bᵀ[j]
  have := Dot.eq.SumMul__0 Ai Bj
  conv_lhs => erw [this]
  rw [Sum_0.eq.SumStack_Get]
  apply SumStack.of.All_Eq
    (X := fun k => (Ai * Bj)[k])
    (Y := fun k => id (α := Tensor α []) Ai[k] * id (α := Tensor α []) B[k][j])
  intro k
  simp [GetElem.getElem]
  conv_lhs => erw [GetMul.eq.MulGetS.fin]
  have h := EqGetT.fin B k j
  have := congrArg (fun x => Ai[k] * x) h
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
  erw [Vector.GetMap.eq.UFnGet.fin]
  simp [GetElem.getElem, HMul.hMul, id]
  congr

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (A : NDArray α [m, l])
  (B : NDArray α [l, n])
  (i : Fin m)
  (j : Fin n) :
-- imply
  (A ⬝ᵥ B)[i][j] = ([k : l] id (α := NDArray α []) A[i][k] * id (α := NDArray α []) B[k][j]).sum 0 := by
-- proof
  rw [GetDot.eq.DotGetS.ndarray]
  let Ai : NDArray α [l] := A[i]
  let Bj : NDArray α [l] := B.T[j]
  have := Dot.eq.SumMul__0.ndarray Ai Bj
  erw [this]
  rw [Sum_0.eq.SumStack_Get.ndarray]
  apply SumStack.of.All_Eq.ndarray
    (X := fun k => (Ai * Bj)[k])
    (Y := fun k => id (α := NDArray α []) Ai[k] * id (α := NDArray α []) B[k][j])
  intro k
  exact (GetMul.eq.MulGetS.ndarray Ai Bj k).trans
    ((congrArg (fun y => Mul.mul Ai[k] y) (EqGetT.ndarray B k j)).trans
      (Tensor.Mul.ndarray (id (α := NDArray α []) Ai[k])
        (id (α := NDArray α []) B[k][j])).symm)

private lemma body
  [Mul α] [Add α] [Zero α]
-- given
  (A : Tensor α [l])
  (B : Tensor α [l, n])
  (j : Fin n) :
-- imply
  (A ⬝ᵥ B).get ⟨j, by simp [List.matmul_shape, Tensor.length]⟩ = ∑ k < l, id (α := Tensor α []) A[k] * id (α := Tensor α []) B[k][j] := by
-- proof
  let Au : Tensor α [1, l] := A.unsqueeze 0
  have h := Dot.eq.GetDotUnsqueeze_0 A B
  have hg := congrArg (fun t => t.get ⟨j.val, by simp [List.matmul_shape, Tensor.length]⟩) h
  rw [hg]
  have h' := main Au B ⟨0, by simp⟩ j
  simp only [id, GetElem.getElem] at h'
  erw [h']
  let A0 : Tensor α [l] := Au.get ⟨0, by simp [Tensor.length]⟩
  apply SumStack.of.All_Eq
    (X := fun k => id (α := Tensor α []) A0[k] * id (α := Tensor α []) B[k][j])
    (Y := fun k => id (α := Tensor α []) A[k] * id (α := Tensor α []) B[k][j])
  intro k
  simp only [A0, Au]
  erw [EqGetUnsqueeze_0.fin]
  congr

private lemma ndarray_body
  [Mul α] [Add α] [Zero α]
-- given
  (A : NDArray α [l])
  (B : NDArray α [l, n])
  (j : Fin n) :
-- imply
  (A ⬝ᵥ B).get j =
    ([k : l] id (α := NDArray α []) A[k] * id (α := NDArray α []) B[k][j]).sum 0 := by
-- proof
  let Au : NDArray α [1, l] := A.unsqueeze 0
  have h := Dot.eq.GetDotUnsqueeze_0.ndarray A B
  have hg := congrArg (fun t => t.get j) h
  rw [hg]
  have h' := ndarray Au B ⟨0, by simp⟩ j
  simp only [id] at h'
  refine h'.trans ?_
  let A0 : NDArray α [l] := Au.get ⟨0, by simp [NDArray.length]⟩
  apply SumStack.of.All_Eq.ndarray
    (X := fun k => id (α := NDArray α []) A0[k] * id (α := NDArray α []) B[k][j])
    (Y := fun k => id (α := NDArray α []) A[k] * id (α := NDArray α []) B[k][j])
  intro k
  have hu : Au.get ⟨0, by simp [NDArray.length]⟩ = A :=
    EqGetUnsqueeze_0.ndarray A
  simp only [A0]
  erw [hu]
  simp [id, GetElem.getElem]

@[path, fin]
private lemma une
  [Mul α] [Add α] [Zero α]
-- given
  (A : Tensor α [l])
  (B : Tensor α [l, n])
  (j : Fin n) :
-- imply
  (A ⬝ᵥ B)[j]'(by simp [List.matmul_shape, Tensor.length]) = ∑ k < l, id (α := Tensor α []) A[k] * id (α := Tensor α []) B[k][j] :=
-- proof
  body A B j

@[path]
private lemma ndarray_une
  [Mul α] [Add α] [Zero α]
-- given
  (A : NDArray α [l])
  (B : NDArray α [l, n])
  (j : Fin n) :
-- imply
  (A ⬝ᵥ B)[j]'(by simp [List.matmul_shape, NDArray.length]) =
    ([k : l] id (α := NDArray α []) A[k] * id (α := NDArray α []) B[k][j]).sum 0 :=
-- proof
  ndarray_body A B j


-- created on 2026-08-14
-- updated on 2026-12-27
