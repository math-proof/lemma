import Lemma.Tensor.Unsqueeze.eq.OfVectorMap_FunUnsqueeze
import Lemma.Tensor.OfVectorMapToVector.eq.Stack
open Tensor


@[path]
private lemma main
-- given
  (X : Tensor α (n :: s))
  (d : ℕ) :
-- imply
  X.unsqueeze (d + 1) = [i < n] (X[i].unsqueeze d) := by
-- proof
  rw [Unsqueeze.eq.OfVectorMap_FunUnsqueeze]
  apply OfVectorMapToVector.eq.Stack

@[path]
private lemma ndarray
-- given
  (X : NDArray α (n :: s))
  (d : ℕ) :
-- imply
  X.unsqueeze (d + 1) = [i : n] (X[i].unsqueeze d) := by
-- proof
  rw [Unsqueeze.eq.OfVectorMap_FunUnsqueeze.ndarray]
  apply OfVectorMapToVector.eq.Stack.ndarray (g := fun s => s.insertIdx d 1) (f := fun Y : NDArray α s => Y.unsqueeze d)


-- created on 2025-07-13
-- updated on 2026-12-21
