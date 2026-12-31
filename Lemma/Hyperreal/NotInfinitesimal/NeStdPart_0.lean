module
public import Lemma.Hyperreal.EqSt_0.of.Infinitesimal
open Hyperreal ArchimedeanClass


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
-- updated on 2027-01-01
