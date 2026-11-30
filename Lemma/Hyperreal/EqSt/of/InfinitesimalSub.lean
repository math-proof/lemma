module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Hyperreal.IsSt.is.Le0Mk.EqStdPart
open Hyperreal ArchimedeanClass
public section


@[path]
private lemma main
  {x : ℝ*}
  {r : ℝ}
-- given
  (h : (x - r) → 0) :
-- imply
  stdPart x = r := by
-- proof
  apply (Le0Mk.EqStdPart.of.IsSt h).right


-- created on 2025-12-09
-- updated on 2026-11-29
