import Lemma.Tensor.GetAppend.eq.AppendGetS
import Lemma.Tensor.GetAppend.eq.Get
import Lemma.Tensor.SEqGetS.of.SEq.GtLength
open Bool Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetAppend.eq.Get.of.Lt)
- [fin](?lemma=Tensor.GetAppend.eq.Get.of.Lt.fin)
-/
@[path, fin]
private lemma main
-- given
  (h : i < n)
  (A : Tensor α (n :: s))
  (B : Tensor α (m :: s)) :
-- imply
  have : i < n + m := by linarith
  (Tensor.vstack A B)[i] = A[i] := by
-- proof
  let i : Fin n := ⟨i, h⟩
  have := GetAppend.eq.Get A B i
  simp_all
  assumption

@[path]
private lemma ndarray
-- given
  (h : i < n)
  (A : NDArray α (n :: s))
  (B : NDArray α (m :: s)) :
-- imply
  have : i < n + m := by linarith
  (NDArray.vstack A B)[i] = A[i] := by
-- proof
  let i : Fin n := ⟨i, h⟩
  have := GetAppend.eq.Get.ndarray A B i
  simp_all
  assumption

@[path]
private lemma batch
-- given
  (h : j < n)
  (A : Tensor α ([d] ++ n :: s))
  (B : Tensor α ([d] ++ m :: s))
  (i : Fin d) :
-- imply
  have : j < n + m := Nat.lt_add_right m h
  (A ++ B)[i, j] = A[i][j] := by
-- proof
  apply Eq.of.SEq
  apply (SEqGetS.of.SEq.GtLength (i := j) (by simp [Tensor.length]; omega) (SEq.of.Eq (GetAppend.eq.AppendGetS A B i))).trans
  apply SEq.of.Eq
  apply main h

@[path]
private lemma ndarray_batch
-- given
  (h : j < n)
  (A : NDArray α ([d] ++ n :: s))
  (B : NDArray α ([d] ++ m :: s))
  (i : Fin d) :
-- imply
  have : j < n + m := Nat.lt_add_right m h
  (A ++ B)[i, j] = A[i][j] := by
-- proof
  apply Eq.of.SEq
  apply (SEqGetS.of.SEq.GtLength.ndarray (i := j) (by simp [NDArray.length]; omega) (SEq.of.Eq (GetAppend.eq.AppendGetS.ndarray A B i))).trans
  apply SEq.of.Eq
  apply ndarray h


-- created on 2025-06-01
-- updated on 2026-12-22
