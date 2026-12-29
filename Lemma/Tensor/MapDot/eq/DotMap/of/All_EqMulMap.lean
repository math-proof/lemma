import Lemma.Tensor.MapCast.as.MapBFn.of.Eq
import Instance.LinearAlgebra.Matrix.Matmul
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.MapDot.eq.DotMap.of.All_EqMulMap)
- [comm](?lemma=Tensor.DotMap.eq.MapDot.of.All_EqMulMap)
-/
@[path, comm]
private lemma main
  [Mul α] [Add α] [Zero α]
  {f : α → α → α}
-- given
  (h_mul : ∀ {s : List ℕ} (X : Tensor α s) (c b : α), X.map (f · b) * c = (X * c).map (f · b))
  (A : Tensor α (n :: s))
  (B C : Tensor α []) :
-- imply
  (A ⬝ᵥ C).map (f · B.data[0]) = A.map (f · B.data[0]) ⬝ᵥ C := by
-- proof
  apply Eq.symm
  simp only [Dot.dot]
  unfold einsum
  have h : A.map (f · B.data[0]) * C.data[0] = (A * C.data[0]).map (f · B.data[0]) :=
    h_mul A C.data[0] B.data[0]
  refine Eq.trans (congrArg (cast (by simp [List.matmul_shape])) h) ?_
  apply Cast_MapBFn.eq.MapCast.of.Eq
  simp [List.matmul_shape]

@[path, comm]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {f : α → α → α}
-- given
  (h_mul : ∀ {s : List ℕ} (X : NDArray α s) (c b : α), X.map (f · b) * c = (X * c).map (f · b))
  (A : NDArray α (n :: s))
  (B C : NDArray α []) :
-- imply
  (A ⬝ᵥ C).map (f · (B.data ⟨0, by simp⟩)) = A.map (f · (B.data ⟨0, by simp⟩)) ⬝ᵥ C := by
-- proof
  apply Eq.symm
  simp only [Dot.dot]
  unfold NDArray.einsum
  have h : A.map (f · (B.data ⟨0, by simp⟩)) * C.data ⟨0, by simp⟩ =
      (A * C.data ⟨0, by simp⟩).map (f · (B.data ⟨0, by simp⟩)) :=
    h_mul A (C.data ⟨0, by simp⟩) (B.data ⟨0, by simp⟩)
  refine Eq.trans (congrArg (cast (by simp [List.matmul_shape])) h) ?_
  apply Cast_MapBFn.eq.MapCast.of.Eq.ndarray
  simp [List.matmul_shape]


-- created on 2026-08-15
-- updated on 2026-12-13
