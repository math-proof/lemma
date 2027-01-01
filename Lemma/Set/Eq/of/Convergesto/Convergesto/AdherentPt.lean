import Mathlib
import Initialize.Tactic.Attr.Basic
import Mathlib.Data.Real.Sign
import Theorem.Analysis.Section_9_1.Part3
import Theorem.Analysis.Section_9_3
open Chapter9
open Chapter9.Convergesto


/--
[Convergesto.uniq](https://github.com/teorth/analysis/blob/main/Analysis/Section_9_3.lean)
-/
@[path]
private lemma main
  {E:Set ℝ}
  {f: ℝ → ℝ}
  {L L' x₀ : ℝ}
-- given
  (h: AdherentPt x₀ E)
  (hf: Convergesto E f L x₀)
  (hf': Convergesto E f L' x₀) :
-- imply
  L = L' :=
-- proof
  Chapter9.Convergesto.uniq h hf hf'


-- created on 2026-10-22
