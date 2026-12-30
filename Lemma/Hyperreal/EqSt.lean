import Lemma.Hyperreal.EqStdPart
import Lemma.Hyperreal.Infinitesimal0
open Hyperreal ArchimedeanClass


@[path]
private lemma main
-- given
  (r : ℝ) :
-- imply
  stdPart (r : ℝ*) = r := by
-- proof
  apply EqStdPart
  simp


-- created on 2025-12-11
-- updated on 2026-10-26
