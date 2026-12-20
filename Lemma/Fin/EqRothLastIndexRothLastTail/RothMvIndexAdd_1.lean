module
public import Lemma.Fin.EqRothLastIndex_Last.of.RothMvIndex
public import Lemma.Fin.EqRothLastIndex.RothMvIndex
public import Lemma.Fin.EqRothLastTail.RothMvIndexAdd_1
open MathlibExt.NumberTheory.RothAuxiliary Fin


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
  · rw [EqRothLastIndex.RothMvIndex, EqRothLastTail.RothMvIndexAdd_1]


-- created on 2026-10-21
-- updated on 2026-12-20
