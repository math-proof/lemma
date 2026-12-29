import Lemma.Tensor.GetDot.eq.SumStack_MulGetS
open Tensor
set_option maxHeartbeats 500000


/--
attribute generated:
- [path](?lemma=Tensor.Dot.eq.Stack_SumStack_MulGetS)
- [fin](?lemma=Tensor.Dot.eq.Stack_SumStack_MulGetS.fin)
-/
@[path, fin]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (A : Tensor α [m, l])
  (B : Tensor α [l, n]) :
-- imply
  A ⬝ᵥ B = [i < m] [j < n] ∑ k < l, id (α := Tensor α []) A[i][k] * id (α := Tensor α []) B[k][j] := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro (i : Fin m)
  apply Eq.of.All_EqGetS.fin
  intro (j : Fin n)
  have : ([i < m] [j < n] ∑ k < l, id (α := Tensor α []) A[i][k] * id (α := Tensor α []) B[k][j])[i][j] =
      ∑ k < l, id (α := Tensor α []) A[i][k] * id (α := Tensor α []) B[k][j] := by
    erw [EqGetStack (fun a : Fin m => [b < n] ∑ k < l, id (α := Tensor α []) A[a][k] * id (α := Tensor α []) B[k][b]) i]
    erw [EqGetStack (fun b : Fin n => ∑ k < l, id (α := Tensor α []) A[i][k] * id (α := Tensor α []) B[k][b]) j]
  exact (GetDot.eq.SumStack_MulGetS.fin A B i j).trans this.symm

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (A : NDArray α [m, l])
  (B : NDArray α [l, n]) :
-- imply
  A ⬝ᵥ B = [i : m] [j : n] ([k : l] id (α := NDArray α []) A[i][k] * id (α := NDArray α []) B[k][j]).sum 0 := by
-- proof
  apply Eq.of.All_EqGetS.ndarray (m := m) (s := [n])
  intro (i : Fin m)
  apply Eq.of.All_EqGetS.ndarray (m := n) (s := [])
  intro (j : Fin n)
  have : ([a : m] [b : n] ([k : l] id (α := NDArray α []) A[a][k] * id (α := NDArray α []) B[k][b]).sum 0)[i][j] =
      ([k : l] id (α := NDArray α []) A[i][k] * id (α := NDArray α []) B[k][j]).sum 0 := by
    erw [EqGetStack.ndarray (fun a : Fin m => [b : n] ([k : l] id (α := NDArray α []) A[a][k] * id (α := NDArray α []) B[k][b]).sum 0) i]
    erw [EqGetStack.ndarray (fun b : Fin n => ([k : l] id (α := NDArray α []) A[i][k] * id (α := NDArray α []) B[k][b]).sum 0) j]
    rfl
  exact (GetDot.eq.SumStack_MulGetS.ndarray A B i j).trans this.symm

@[path, fin]
private lemma une
  [Mul α] [Add α] [Zero α]
-- given
  (A : Tensor α [l])
  (B : Tensor α [l, n]) :
-- imply
  A ⬝ᵥ B = [j < n] ∑ k < l, id (α := Tensor α []) A[k] * id (α := Tensor α []) B[k][j] := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro (j : Fin n)
  have : ([j < n] ∑ k < l, id (α := Tensor α []) A[k] * id (α := Tensor α []) B[k][j])[j] =
      ∑ k < l, id (α := Tensor α []) A[k] * id (α := Tensor α []) B[k][j] := by
    erw [EqGetStack (fun b : Fin n => ∑ k < l, id (α := Tensor α []) A[k] * id (α := Tensor α []) B[k][b]) j]
  exact (GetDot.eq.SumStack_MulGetS.une.fin A B j).trans this.symm

@[path]
private lemma ndarray_une
  [Mul α] [Add α] [Zero α]
-- given
  (A : NDArray α [l])
  (B : NDArray α [l, n]) :
-- imply
  A ⬝ᵥ B = [j : n] ([k : l] id (α := NDArray α []) A[k] * id (α := NDArray α []) B[k][j]).sum 0 := by
-- proof
  apply Eq.of.All_EqGetS.ndarray (m := n) (s := [])
  intro (j : Fin n)
  have : ([b : n] ([k : l] id (α := NDArray α []) A[k] * id (α := NDArray α []) B[k][b]).sum 0)[j] =
      ([k : l] id (α := NDArray α []) A[k] * id (α := NDArray α []) B[k][j]).sum 0 := by
    erw [EqGetStack.ndarray (fun b : Fin n => ([k : l] id (α := NDArray α []) A[k] * id (α := NDArray α []) B[k][b]).sum 0) j]
    rfl
  exact (GetDot.eq.SumStack_MulGetS.ndarray_une A B j).trans this.symm


-- created on 2026-08-14
-- updated on 2026-12-29
