import Lemma.Tensor.Eq.is.All_EqGetS
import Lemma.Tensor.EqGet0_0
import Lemma.Tensor.EqGetStack
open Tensor


@[path]
private lemma main
  [Zero α]
-- given
  (s : List ℕ)
  (n : ℕ) :
-- imply
  [_ < n] (0 : Tensor α s) = 0 := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro i
  conv_rhs => erw [EqGet0_0.fin]
  exact EqGetStack.fin (fun _ => (0 : Tensor α s)) i

@[path]
private lemma ndarray
  [Zero α]
-- given
  (s : List ℕ)
  (n : ℕ) :
-- imply
  [_ : n] (0 : NDArray α s) = 0 := by
-- proof
  rfl


-- created on 2026-07-23
-- updated on 2026-12-20
