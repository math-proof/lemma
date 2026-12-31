import Lemma.Hyperreal.StdPartAdd.eq.AddStdPart.NotInfinite
import Lemma.Int.Sub.eq.Add_Neg
open Hyperreal Int ArchimedeanClass


@[path]
private lemma main
  {x : ℝ*}
-- given
  (h : ¬x → ∞)
  (r : ℝ) :
-- imply
  stdPart (x - r) = stdPart x - r := by
-- proof
  have h := StdPartAdd.eq.AddStdPart.NotInfinite h (-r)
  simp at h
  rw [Add_Neg.eq.Sub] at h
  rw [h]
  rw [Sub.eq.Add_Neg]


-- created on 2025-12-21
-- updated on 2027-01-01
