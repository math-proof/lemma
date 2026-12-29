import Lemma.Tensor.SoftmaxAdd.eq.Softmax
import Lemma.Tensor.Sub.eq.Add_Neg
open Tensor


@[path]
private lemma main
  [ExpRing α]
-- given
  (X : Tensor α s)
  (δ : α)
  (d : ℕ):
-- imply
  (X - δ).softmax d = X.softmax d := by
-- proof
  have := SoftmaxAdd.eq.Softmax X (-δ) d
  rwa [Add_Neg.eq.Sub] at this

@[path]
private lemma ndarray
  [ExpRing α]
-- given
  (X : NDArray α s)
  (δ : α)
  (d : ℕ) :
-- imply
  (X - δ).softmax d = X.softmax d := by
-- proof
  have := SoftmaxAdd.eq.Softmax.ndarray X (-δ) d
  rwa [Add_Neg.eq.Sub.ndarray] at this


-- created on 2025-12-04
-- updated on 2026-12-29
