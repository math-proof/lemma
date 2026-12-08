import Lemma.Vector.SoftmaxAdd.eq.Softmax
import Lemma.Vector.Sub.eq.Add_Neg
open Vector


@[path]
private lemma main
  [ExpRing α]
-- given
  (x : List.Vector α n)
  (δ : α) :
-- imply
  (x - δ).softmax = x.softmax := by
-- proof
  have := SoftmaxAdd.eq.Softmax x (-δ)
  rwa [Add_Neg.eq.Sub] at this

@[path]
private lemma Fun
  [ExpRing α]
-- given
  (x : Fin n → α)
  (δ : α) :
-- imply
  (x - δ).softmax = x.softmax := by
-- proof
  have := SoftmaxAdd.eq.Softmax.fun x (-δ)
  rwa [← Sub.eq.Add_Neg.fun] at this


-- created on 2025-12-03
-- updated on 2026-12-08
