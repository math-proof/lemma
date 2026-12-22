import Lemma.Tensor.GetAppend.eq.AppendGetS
open Tensor


@[path]
private lemma main
-- given
  (A : Tensor α [d, n])
  (B : Tensor α [d, m])
  (i : Fin d) :
-- imply
  (A.hstack B)[i] = Tensor.vstack (id (α := Tensor α [n]) A[i]) (id (α := Tensor α [m]) B[i]) := by
-- proof
  let A' : Tensor α ([d] ++ n :: []) := A
  let B' : Tensor α ([d] ++ m :: []) := B
  apply (congrArg (fun X : Tensor α [d, n + m] => X[i]) (rfl : A.hstack B = A' ++ B')).trans
  apply (GetAppend.eq.AppendGetS A' B' i).trans (by rw [Tensor.vstack])

@[path]
private lemma ndarray
-- given
  (A : NDArray α [d, n])
  (B : NDArray α [d, m])
  (i : Fin d) :
-- imply
  (A.hstack B)[i] = NDArray.vstack (id (α := NDArray α [n]) A[i]) (id (α := NDArray α [m]) B[i]) := by
-- proof
  let A' : NDArray α ([d] ++ n :: []) := A
  let B' : NDArray α ([d] ++ m :: []) := B
  apply (congrArg (fun X : NDArray α [d, n + m] => X[i]) (rfl : A.hstack B = A' ++ B')).trans
  apply (GetAppend.eq.AppendGetS.ndarray A' B' i).trans (by rw [NDArray.vstack])


-- created on 2026-09-01
-- updated on 2026-12-22
