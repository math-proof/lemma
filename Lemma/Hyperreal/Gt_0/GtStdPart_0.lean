import Lemma.Hyperreal.LeStdPart_0.Le_0
open Hyperreal ArchimedeanClass


@[path]
private lemma main
  {x : ℝ*}
-- given
  (h : stdPart x > 0) :
-- imply
  x > 0 := by
-- proof
  contrapose! h
  have := LeStdPart_0.Le_0 h
  linarith


-- created on 2025-12-11
