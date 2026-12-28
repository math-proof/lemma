import Lemma.Tensor.KeepdimNeg.eq.NegKeepdim
import Lemma.Tensor.SoftmaxAdd_Keepdim.eq.Softmax
open Tensor Int


@[path]
private lemma main
  [ExpRing α]
  {d : ℕ}
-- given
  (X : Tensor α s)
  (δ : Tensor α (s.eraseIdx d)) :
-- imply
  (X - δ.keepdim).softmax d = X.softmax d := by
-- proof
  have := SoftmaxAdd_Keepdim.eq.Softmax X (-δ)
  rw [KeepdimNeg.eq.NegKeepdim] at this
  rwa [Add_Neg.eq.Sub] at this

@[path]
private lemma ndarray
  [ExpRing α]
  {d : ℕ}
-- given
  (X : NDArray α s)
  (δ : NDArray α (s.eraseIdx d)) :
-- imply
  (X - δ.keepdim).softmax d = X.softmax d := by
-- proof
  have := SoftmaxAdd_Keepdim.eq.Softmax.ndarray X (-δ)
  rw [KeepdimNeg.eq.NegKeepdim.ndarray] at this
  rwa [Add_Neg.eq.Sub] at this


-- created on 2025-12-04
-- updated on 2026-12-28
