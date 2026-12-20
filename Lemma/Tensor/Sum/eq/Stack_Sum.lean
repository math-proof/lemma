import Lemma.Tensor.Sum.eq.OfVectorMapToVector
import Lemma.Tensor.OfVectorMapToVector.eq.Stack
open Tensor


@[path]
private lemma main
  [Add α] [Zero α]
  {d : ℕ}
-- given
  (X : Tensor α (n :: s)) :
-- imply
  X.sum (d + 1) = [i < n] (X[i].sum d) := by
-- proof
  rw [Sum.eq.OfVectorMapToVector]
  apply OfVectorMapToVector.eq.Stack (g := fun s => s.eraseIdx d)

@[path]
private lemma ndarray
  [Add α] [Zero α]
  {d : ℕ}
-- given
  (X : NDArray α (n :: s)) :
-- imply
  X.sum (d + 1) = [i : n] (X[i].sum d) := by
-- proof
  rw [Sum.eq.OfVectorMapToVector.ndarray]
  apply OfVectorMapToVector.eq.Stack.ndarray (g := fun s => s.eraseIdx d) (f := fun Y : NDArray α s => Y.sum d)


-- created on 2025-06-24
-- updated on 2026-12-20
