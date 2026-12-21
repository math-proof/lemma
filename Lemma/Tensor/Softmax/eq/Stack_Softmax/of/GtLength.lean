import Lemma.Tensor.Softmax.eq.OfVectorMap_FunSoftmax.of.GtLength
open Tensor


@[path]
private lemma main
  [Exp α]
  {d : ℕ}
-- given
  (h : s.length > d)
  (X : Tensor α (n :: s)) :
-- imply
  X.softmax (d + 1) = [i < n] (X[i].softmax d) := by
-- proof
  rw [Softmax.eq.OfVectorMap_FunSoftmax.of.GtLength h]
  exact OfVectorMapToVector.eq.Stack (g := id) (fun x => x.softmax d) X


-- created on 2025-11-30
-- updated on 2026-12-21
