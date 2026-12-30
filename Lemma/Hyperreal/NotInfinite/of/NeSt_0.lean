module
public import Lemma.Hyperreal.EqStdPart_0
open Hyperreal ArchimedeanClass
public section


@[path]
private lemma main
  {x : ℝ*}
-- given
  (h : stdPart x ≠ 0) :
-- imply
  ¬(x → ∞) :=
-- proof
  mt EqStdPart_0 h


-- created on 2025-12-09
-- updated on 2026-11-29
