import Lemma.Hyperreal.GeStdPart_0.Ge_0
import Lemma.Hyperreal.LeStdPart_0.Le_0
import Lemma.Hyperreal.StNeg.eq.NegSt
import Lemma.Int.Abs.eq.Neg.Le_0
import Lemma.Int.EqAbs.is.Ge_0
open Hyperreal Int ArchimedeanClass


@[path]
private lemma main
-- given
  (x : ℝ*) :
-- imply
  stdPart |x| = |stdPart x| := by
-- proof
  if h_x : x ≥ 0 then
    have := GeStdPart_0.Ge_0 h_x
    repeat rw [EqAbs.of.Ge_0 (by assumption)]
  else
    simp at h_x
    have := LeStdPart_0.Le_0 (by linarith)
    repeat rw [Abs.eq.Neg.Le_0 (by linarith)]
    rw [StNeg.eq.NegSt]


-- created on 2025-12-21
