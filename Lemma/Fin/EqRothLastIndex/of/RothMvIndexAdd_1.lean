module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Lemma.Fin.EqRothLastIndex_Last.of.RothMvIndex
public import Lemma.Fin.EqRothLastIndexCastSucc.of.RothMvIndex
public import Lemma.Fin.EqRothLastTail.of.RothMvIndexAdd_1
open MathlibExt.NumberTheory.RothAuxiliary
open Fin
public section


@[path]
private lemma main
  {n : ℕ}
-- given
  (d : RothMvIndex (n + 1)) :
-- imply
  rothLastIndex (rothLastTail d) (d (Fin.last n)) = d := by
-- proof
  ext h
  refine Fin.lastCases ?_ (fun j ↦ ?_) h
  · rw [EqRothLastIndex_Last.of.RothMvIndex]
  · rw [EqRothLastIndexCastSucc.of.RothMvIndex, EqRothLastTail.of.RothMvIndexAdd_1]


-- created on 2026-10-21
-- updated on 2026-11-29
