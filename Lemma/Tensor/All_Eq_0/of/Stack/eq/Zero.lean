import Lemma.Tensor.EqGetStack
import Lemma.Tensor.EqGet0_0
open Tensor


@[path]
private lemma main
  [Zero α]
  {f : Fin n → Tensor α s}
-- given
  (h : [i < n] f i = 0) :
-- imply
  ∀ i : Fin n, f i = 0 := by
-- proof
  intro i
  rw [← EqGetStack f i, h]
  apply EqGet0_0.fin

@[path]
private lemma ndarray
  [Zero α]
  {f : Fin n → NDArray α s}
-- given
  (h : [i : n] f[i] = 0) :
-- imply
  ∀ i : Fin n, f[i] = 0 := by
-- proof
  intro i
  change f[i] = 0
  rw [← EqGetStack.ndarray f i, h]
  exact EqGet0_0.ndarray _


-- created on 2022-01-01
-- updated on 2026-12-15
