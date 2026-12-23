import Lemma.Tensor.EqGetT
import Def.LinearAlgebra.Matrix.Dense
open scoped Matrix
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.ToMatrixT.eq.TToMatrix)
- [comm](?lemma=Tensor.TToMatrix.eq.ToMatrixT)
-/
@[path, comm]
private lemma main
-- given
  (X : Tensor α [m, n]) :
-- imply
  Xᵀ.toMatrix = (X.toMatrix)ᵀ := by
-- proof
  ext i j
  exact X.EqGetT j i

@[path, comm]
private lemma ndarray
-- given
  (X : NDArray α [m, n]) :
-- imply
  X.T.toMatrix = (X.toMatrix)ᵀ := by
-- proof
  ext i j
  have hL : X.T.toMatrix i j = X.T[i, j] := by
    apply ndarray_data_injective
    funext k
    fin_cases k
    simp [NDArray.toMatrix, GetElem.getElem, NDArray.get, List.prod_cons]
  have hR : (X.toMatrix)ᵀ i j = X[j, i] := by
    simp only [Matrix.transpose_apply, NDArray.toMatrix]
    apply ndarray_data_injective
    funext k
    fin_cases k
    simp [GetElem.getElem, NDArray.get, List.prod_cons]
  rw [hL, hR]
  exact Tensor.EqGetT.ndarray X j i


-- created on 2026-09-07
-- updated on 2026-12-23
