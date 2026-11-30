module
public import Def.Analysis.Real.Limits.Basic
public import Initialize.Tactic.Attr.Basic
open ArchimedeanClass
public section


@[path]
private lemma main
  {x : ℝ*}
-- given
  (h : x → ∞) :
-- imply
  stdPart x = 0 := by
-- proof
  apply ArchimedeanClass.stdPart_eq_zero.mpr (ne_of_lt h)


-- created on 2025-12-12
-- updated on 2026-11-29
