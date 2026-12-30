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
  have entry {a b : ℕ} (Z : NDArray α [a, b]) (r : Fin a) (c : Fin b) : Z.toMatrix r c = Z[r, c] := by
    apply ndarray_data_injective
    funext k
    fin_cases k
    simp [NDArray.toMatrix, GetElem.getElem, NDArray.get, NDArray.toVector, List.prod_cons]
  rw [Matrix.transpose_apply, entry X.T i j, entry X j i]
  exact Tensor.EqGetT.ndarray X j i


-- created on 2026-09-07
-- updated on 2026-12-30
