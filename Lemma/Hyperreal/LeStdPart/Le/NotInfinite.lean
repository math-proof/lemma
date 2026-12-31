import Lemma.Hyperreal.LeStdPart_0.Le_0
import Lemma.Hyperreal.StdPartSub.eq.SubStdPart.NotInfinite
open Hyperreal ArchimedeanClass


@[path]
private lemma main
  {x : ℝ*}
  {r : ℝ}
-- given
  (h : ¬x → ∞)
  (h_r : x ≤ r) :
-- imply
  stdPart x ≤ r := by
-- proof
  suffices stdPart (x - r) ≤ 0 by
    rw [StdPartSub.eq.SubStdPart.NotInfinite h] at this
    simpa
  apply LeStdPart_0.Le_0
  simpa using h_r


-- created on 2025-12-21
-- updated on 2027-01-01
