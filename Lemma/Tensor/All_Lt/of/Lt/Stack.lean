import Lemma.Tensor.LtGetS.of.Lt
import Lemma.Tensor.EqGetStack
open Tensor


@[path]
private lemma main
  [LT α]
  {f g : Fin n → Tensor α s}
-- given
  (h : [i < n] f[i] < [i < n] g[i]) :
-- imply
  ∀ i : Fin n, f[i] < g[i] := by
-- proof
  intro i
  have := LtGetS.of.Lt h i
  erw [EqGetStack, EqGetStack] at this
  exact this

@[path]
private lemma ndarray
  [LT α]
  {f g : Fin n → NDArray α s}
-- given
  (h : [i : n] f[i] < [i : n] g[i]) :
-- imply
  ∀ i : Fin n, f[i] < g[i] := by
-- proof
  intro i
  have := LtGetS.of.Lt.ndarray h i
  erw [EqGetStack.ndarray, EqGetStack.ndarray] at this
  exact this


-- created on 2022-03-31
-- updated on 2026-12-20
