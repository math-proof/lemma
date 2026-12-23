import Lemma.Tensor.GetAppend.eq.Get.of.Lt
import Lemma.Tensor.GetHstack.eq.AppendGetS
open Tensor


@[path]
private lemma main
-- given
  (h : j < n)
  (A : Tensor α [d, n])
  (B : Tensor α [d, m])
  (i : Fin d) :
-- imply
  (A.hstack B)[i][j]'(by simp [Tensor.length]; omega) = A[i][j] := by
-- proof
  apply (congrArg (fun t : Tensor α [n + m] => t[j]'(by simp [Tensor.length]; omega)) (by simpa using GetHstack.eq.AppendGetS A B i)).trans
  apply GetAppend.eq.Get.of.Lt h

@[path]
private lemma ndarray
-- given
  (h : j < n)
  (A : NDArray α [d, n])
  (B : NDArray α [d, m])
  (i : Fin d) :
-- imply
  (A.hstack B)[i][j]'(by simp [NDArray.length]; omega) = A[i][j] := by
-- proof
  apply (congrArg (fun t : NDArray α [n + m] => t[j]'(by simp [NDArray.length]; omega)) (by simpa using GetHstack.eq.AppendGetS.ndarray A B i)).trans
  apply GetAppend.eq.Get.of.Lt.ndarray h


-- created on 2026-09-01
-- updated on 2026-12-23
