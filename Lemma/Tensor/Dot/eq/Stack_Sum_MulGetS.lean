import Lemma.Tensor.GetDot.eq.Sum_MulGetS
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Dot.eq.Stack_Sum_MulGetS)
- [fin](?lemma=Tensor.Dot.eq.Stack_Sum_MulGetS.fin)
- [comm](?lemma=Tensor.Stack_Sum_MulGetS.eq.Dot)
- [fin.comm](?lemma=Tensor.Stack_Sum_MulGetS.eq.Dot.fin)
-/
@[path, fin, comm, fin.comm]
private lemma main
  [Mul α] [AddCommMonoid α]
-- given
  (A : Tensor α [m, l])
  (B : Tensor α [l, n]) :
-- imply
  A ⬝ᵥ B = [i < m] [j < n] ∑ k : Fin l, id (α := Tensor α []) A[i][k] * id (α := Tensor α []) B[k][j] := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro (i : Fin m)
  apply Eq.of.All_EqGetS.fin
  intro (j : Fin n)
  have : ([i < m] [j < n] ∑ k : Fin l, id (α := Tensor α []) A[i][k] * id (α := Tensor α []) B[k][j])[i][j] =
      ∑ k : Fin l, id (α := Tensor α []) A[i][k] * id (α := Tensor α []) B[k][j] := by
    erw [EqGetStack (fun a : Fin m => [b < n] ∑ k : Fin l, id (α := Tensor α []) A[a][k] * id (α := Tensor α []) B[k][b]) i]
    erw [EqGetStack (fun b : Fin n => ∑ k : Fin l, id (α := Tensor α []) A[i][k] * id (α := Tensor α []) B[k][b]) j]
  exact (GetDot.eq.Sum_MulGetS.fin A B i j).trans this.symm

@[path, comm]
private lemma ndarray
  [Mul α] [AddCommMonoid α]
-- given
  (A : NDArray α [m, l])
  (B : NDArray α [l, n]) :
-- imply
  A ⬝ᵥ B = [i : m] [j : n] ∑ k : Fin l, id (α := NDArray α []) A[i][k] * id (α := NDArray α []) B[k][j] := by
-- proof
  apply Eq.of.All_EqGetS.ndarray (m := m) (s := [n])
  intro (i : Fin m)
  apply Eq.of.All_EqGetS.ndarray (m := n) (s := [])
  intro (j : Fin n)
  have : ([a : m] [b : n] ∑ k : Fin l, id (α := NDArray α []) A[a][k] * id (α := NDArray α []) B[k][b])[i][j] =
      ∑ k : Fin l, id (α := NDArray α []) A[i][k] * id (α := NDArray α []) B[k][j] := by
    erw [EqGetStack.ndarray (fun a : Fin m => [b : n] ∑ k : Fin l, id (α := NDArray α []) A[a][k] * id (α := NDArray α []) B[k][b]) i]
    erw [EqGetStack.ndarray (fun b : Fin n => ∑ k : Fin l, id (α := NDArray α []) A[i][k] * id (α := NDArray α []) B[k][b]) j]
    rfl
  exact (GetDot.eq.Sum_MulGetS.ndarray A B i j).trans this.symm

@[path, fin, comm, fin.comm]
private lemma vm
  [Mul α] [AddCommMonoid α]
-- given
  (A : Tensor α [l])
  (B : Tensor α [l, n]) :
-- imply
  A ⬝ᵥ B = [j < n] ∑ k : Fin l, id (α := Tensor α []) A[k] * id (α := Tensor α []) B[k][j] := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro (j : Fin n)
  have : ([j < n] ∑ k : Fin l, id (α := Tensor α []) A[k] * id (α := Tensor α []) B[k][j])[j] =
      ∑ k : Fin l, id (α := Tensor α []) A[k] * id (α := Tensor α []) B[k][j] := by
    erw [EqGetStack (fun b : Fin n => ∑ k : Fin l, id (α := Tensor α []) A[k] * id (α := Tensor α []) B[k][b]) j]
  exact (GetDot.eq.Sum_MulGetS.une.fin A B j).trans this.symm

@[path, comm]
private lemma ndarray_vm
  [Mul α] [AddCommMonoid α]
-- given
  (A : NDArray α [l])
  (B : NDArray α [l, n]) :
-- imply
  A ⬝ᵥ B = [j : n] ∑ k : Fin l, id (α := NDArray α []) A[k] * id (α := NDArray α []) B[k][j] := by
-- proof
  apply Eq.of.All_EqGetS.ndarray (m := n) (s := [])
  intro (j : Fin n)
  have : ([b : n] ∑ k : Fin l, id (α := NDArray α []) A[k] * id (α := NDArray α []) B[k][b])[j] =
      ∑ k : Fin l, id (α := NDArray α []) A[k] * id (α := NDArray α []) B[k][j] := by
    erw [EqGetStack.ndarray (fun b : Fin n => ∑ k : Fin l, id (α := NDArray α []) A[k] * id (α := NDArray α []) B[k][b]) j]
    rfl
  exact (GetDot.eq.Sum_MulGetS.ndarray_une A B j).trans this.symm

/--
Matrix–vector product as a stack of inner products.
-/
@[path, fin, comm, fin.comm]
private lemma mv
  [Mul α] [AddCommMonoid α]
-- given
  (A : Tensor α [n, k])
  (C : Tensor α [k]) :
-- imply
  A ⬝ᵥ C = [i < n] ∑ p : Fin k, id (α := Tensor α []) A[i][p] * id (α := Tensor α []) C[p] := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro (i : Fin n)
  have : ([i < n] ∑ p : Fin k, id (α := Tensor α []) A[i][p] * id (α := Tensor α []) C[p])[i] =
      ∑ p : Fin k, id (α := Tensor α []) A[i][p] * id (α := Tensor α []) C[p] := by
    erw [EqGetStack (fun a : Fin n => ∑ p : Fin k, id (α := Tensor α []) A[a][p] * id (α := Tensor α []) C[p]) i]
  exact (GetDot.eq.Sum_MulGetS.mv.fin A C i).trans this.symm

@[path, comm]
private lemma ndarray_mv
  [Mul α] [AddCommMonoid α]
-- given
  (A : NDArray α [n, k])
  (C : NDArray α [k]) :
-- imply
  A ⬝ᵥ C = [i : n] ∑ p : Fin k, id (α := NDArray α []) A[i][p] * id (α := NDArray α []) C[p] := by
-- proof
  apply Eq.of.All_EqGetS.ndarray (m := n) (s := [])
  intro (i : Fin n)
  have : ([a : n] ∑ p : Fin k, id (α := NDArray α []) A[a][p] * id (α := NDArray α []) C[p])[i] =
      ∑ p : Fin k, id (α := NDArray α []) A[i][p] * id (α := NDArray α []) C[p] := by
    erw [EqGetStack.ndarray (fun a : Fin n => ∑ p : Fin k, id (α := NDArray α []) A[a][p] * id (α := NDArray α []) C[p]) i]
    rfl
  exact (GetDot.eq.Sum_MulGetS.ndarray_mv A C i).trans this.symm


-- created on 2018-04-02
-- updated on 2026-12-29
