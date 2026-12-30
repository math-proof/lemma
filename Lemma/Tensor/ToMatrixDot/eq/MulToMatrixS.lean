import Lemma.Tensor.GetDot.eq.Sum_MulGetS
import Lemma.Tensor.Mul
import Def.LinearAlgebra.Matrix.Dense
open Tensor


@[path]
private lemma main
  [Mul α] [AddCommMonoid α]
-- given
  (X : Tensor α [m, l])
  (Y : Tensor α [l, n]) :
-- imply
  (X ⬝ᵥ Y).toMatrix = X.toMatrix * Y.toMatrix := by
-- proof
  ext i j
  apply Eq.trans (GetDot.eq.Sum_MulGetS X Y i j)
  apply Eq.trans _ (Matrix.mul_apply (M := X.toMatrix) (N := Y.toMatrix) (i := i) (k := j)).symm
  apply Finset.sum_congr rfl
  intro k _
  apply Tensor.Mul

@[path]
private lemma ndarray
  [Mul α] [AddCommMonoid α]
-- given
  (X : NDArray α [m, l])
  (Y : NDArray α [l, n]) :
-- imply
  (X ⬝ᵥ Y).toMatrix = X.toMatrix * Y.toMatrix := by
-- proof
  ext i j
  have hget : ∀ {a b : ℕ} (Z : NDArray α [a, b]) (i : Fin a) (j : Fin b), Z[i][j] = Z.toMatrix i j := by
    intro a b Z i j
    apply ndarray_data_injective
    funext k
    fin_cases k
    simp [NDArray.toMatrix, GetElem.getElem, NDArray.get, NDArray.toVector, List.tail_cons,
      List.prod_cons, List.prod_nil]
  rw [← hget (X ⬝ᵥ Y) i j]
  apply Eq.trans (GetDot.eq.Sum_MulGetS.ndarray X Y i j)
  apply Eq.trans _ (Matrix.mul_apply (M := X.toMatrix) (N := Y.toMatrix) (i := i) (k := j)).symm
  apply Finset.sum_congr rfl
  intro k _
  rw [hget X i k, hget Y k j]
  apply Tensor.Mul.ndarray


-- created on 2026-09-05
-- updated on 2026-12-30
