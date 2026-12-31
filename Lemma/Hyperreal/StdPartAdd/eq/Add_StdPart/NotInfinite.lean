import Lemma.Hyperreal.StdPartAdd.eq.AddStdPart.NotInfinite
import Lemma.Nat.Add
open Hyperreal Nat ArchimedeanClass


@[path]
private lemma main
  {x : ℝ*}
-- given
  (r : ℝ)
  (h : ¬x → ∞) :
-- imply
  stdPart (r + x) = r + stdPart x := by
-- proof
  rw [Add.comm]
  rw [StdPartAdd.eq.AddStdPart.NotInfinite h]
  rw [Add.comm]


-- created on 2025-12-17
-- updated on 2027-01-01
