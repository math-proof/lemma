module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Hyperreal.ImpSub.is.Le0Mk.et.EqStdPart
open Hyperreal ArchimedeanClass
public section


@[path]
private lemma main
  {x : ℝ*}
  {r : ℝ}
-- given
  (h_x : ¬x → ∞)
  (h_st : stdPart x = r) :
-- imply
  (x - r) → 0 := by
-- proof
  apply IsSt.of.Le0Mk.EqStdPart (not_lt.mp h_x) h_st


-- created on 2025-12-09
-- updated on 2026-11-29
