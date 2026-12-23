import Lemma.Tensor.GetAppend.eq.Get_Sub.of.GtAdd.Ge
import Lemma.Tensor.GetHstack.eq.AppendGetS
open Tensor


@[path]
private lemma main
-- given
  (h₀ : j ≥ n)
  (h₁ : n + m > j)
  (A : Tensor α [d, n])
  (B : Tensor α [d, m])
  (i : Fin d) :
-- imply
  (A.hstack B)[i][j] = B[i][j - n]'(by simp [Tensor.length]; omega) := by
-- proof
  apply (congrArg (fun t : Tensor α [n + m] => t[j]) (by simpa using GetHstack.eq.AppendGetS A B i)).trans
  apply GetAppend.eq.Get_Sub.of.GtAdd.Ge h₀ h₁

@[path]
private lemma ndarray
-- given
  (h₀ : j ≥ n)
  (h₁ : n + m > j)
  (A : NDArray α [d, n])
  (B : NDArray α [d, m])
  (i : Fin d) :
-- imply
  (A.hstack B)[i][j] = B[i][j - n]'(by simp [NDArray.length]; omega) := by
-- proof
  apply (congrArg (fun t : NDArray α [n + m] => t[j]) (by simpa using GetHstack.eq.AppendGetS.ndarray A B i)).trans
  apply GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray h₀ h₁


-- created on 2026-09-01
-- updated on 2026-12-23
