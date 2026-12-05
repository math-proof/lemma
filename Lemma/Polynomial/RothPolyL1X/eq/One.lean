module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.RothAuxiliary.Part2
open MathlibExt.NumberTheory.RothAuxiliary Polynomial


@[path]
private lemma main :
-- imply
  rothPolyL1 (X : ℤ[X]) = 1 := by
-- proof
  unfold rothPolyL1 rothFinsuppL1
  rw [toFinsupp_X]
  simp


-- created on 2026-10-21
-- updated on 2026-12-05
