module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Lemma.Fin.EqRothLastIndex_Last.of.RothMvIndex
public import Lemma.Fin.EqRothLastIndexCastSucc.of.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary
open Fin
public section


@[path]
private lemma main
  {n : ℕ}
-- given
  (r : Fin (n + 1) → ℕ)
  (i : RothMvIndex n)
  (a : ℕ) :
-- imply
  rothMvWeight r (rothLastIndex i a) =
    rothMvWeight (fun h ↦ r h.castSucc) i + (a : ℝ) / r (Fin.last n) := by
-- proof
  unfold rothMvWeight
  rw [Fin.sum_univ_castSucc]
  simp only [EqRothLastIndexCastSucc.of.RothMvIndex, EqRothLastIndex_Last.of.RothMvIndex]


-- created on 2026-10-21
-- updated on 2026-11-29
