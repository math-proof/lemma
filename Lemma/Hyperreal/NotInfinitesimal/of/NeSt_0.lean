module
public import Theorem.Hyperreal.EqSt_0.of.Infinitesimal
open Hyperreal ArchimedeanClass
public section


@[path]
private lemma main
  {x : ℝ*}
-- given
  (h : stdPart x ≠ 0) :
-- imply
  ¬(x → 0) :=
-- proof
  mt EqSt_0.of.Infinitesimal h


-- created on 2025-12-09
-- updated on 2026-11-29
