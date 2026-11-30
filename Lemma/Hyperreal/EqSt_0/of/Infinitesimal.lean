module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Hyperreal.EqSt.of.InfinitesimalSub
open Hyperreal Int ArchimedeanClass
public section


@[path]
private lemma main
  {x : ℝ*}
-- given
  (h : x → 0) :
-- imply
  stdPart x = 0 := by
-- proof
  apply EqSt.of.InfinitesimalSub (x := x) (r := 0) (by simpa)


-- created on 2025-12-09
-- updated on 2026-11-29
