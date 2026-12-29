import Lemma.Tensor.GetDot.eq.DotGet
import Lemma.Tensor.GetDot.eq.DotGetS
open Tensor


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (L : Tensor α [l, m])
  (M : Tensor α [m, n])
  (N : Tensor α [n, o])
  (i : Fin l)
  (j : Fin o) :
-- imply
  ((L ⬝ᵥ M) ⬝ᵥ N)[i][j] = (L[i] ⬝ᵥ M) ⬝ᵥ Nᵀ[j] := by
-- proof
  simp [GetElem.getElem]
  erw [GetDot.eq.DotGetS.fin]
  congr 1
  erw [GetDot.eq.DotGet.fin]
  rfl

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (L : NDArray α [l, m])
  (M : NDArray α [m, n])
  (N : NDArray α [n, o])
  (i : Fin l)
  (j : Fin o) :
-- imply
  ((L ⬝ᵥ M) ⬝ᵥ N)[i][j] = (L[i] ⬝ᵥ M) ⬝ᵥ N.T[j] := by
-- proof
  apply (GetDot.eq.DotGetS.ndarray (L ⬝ᵥ M) N i j).trans
  exact congrArg (fun X : NDArray α (List.matmul_shape [m] [m, n]) => X ⬝ᵥ N.T[j])
    (GetDot.eq.DotGet.ndarray L M i)


-- created on 2026-07-09
-- updated on 2026-12-28

