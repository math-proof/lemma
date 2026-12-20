import Lemma.Tensor.Eq.is.All_EqGetS
import Lemma.Tensor.EqGet1_1
import Lemma.Tensor.EqGetStack
open Tensor


@[path]
private lemma main
  [One α]
-- given
  (s : List ℕ)
  (n : ℕ) :
-- imply
  [_ < n] (1 : Tensor α s) = 1 := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro i
  conv_rhs => erw [EqGet1_1.fin]
  exact EqGetStack.fin (fun _ => (1 : Tensor α s)) i

@[path]
private lemma ndarray
  [One α]
-- given
  (s : List ℕ)
  (n : ℕ) :
-- imply
  [_ : n] (1 : NDArray α s) = 1 := by
-- proof
  rfl


-- created on 2026-07-23
-- updated on 2026-12-20
