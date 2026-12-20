import Lemma.Tensor.LeGetS.of.Le
import Lemma.Tensor.EqGetStack
open Tensor


@[path]
private lemma main
  [LE α]
  {f g : Fin n → Tensor α s}
-- given
  (h : [i < n] f[i] ≥ [i < n] g[i]) :
-- imply
  ∀ i : Fin n, f[i] ≥ g[i] := by
-- proof
  intro i
  have := LeGetS.of.Le h i
  erw [EqGetStack, EqGetStack] at this
  exact this

@[path]
private lemma ndarray
  [LE α]
  {f g : Fin n → NDArray α s}
-- given
  (h : [i : n] f[i] ≥ [i : n] g[i]) :
-- imply
  ∀ i : Fin n, f[i] ≥ g[i] := by
-- proof
  intro i
  have := LeGetS.of.Le.ndarray h i
  erw [EqGetStack.ndarray, EqGetStack.ndarray] at this
  exact this


-- created on 2022-03-31
-- updated on 2026-12-20
