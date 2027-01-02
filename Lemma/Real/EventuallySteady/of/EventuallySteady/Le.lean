import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_5_1.Part9
import Theorem.Analysis.Section_5_3.Part12
import Theorem.Analysis.Section_5_epilogue.Part5
import Theorem.Analysis.Section_6_1.Part24
import Abbrev.Sequence.Prop.FunctionNatRat.FunctionNatRat
open Real
open Real.EventuallySteady


/--
[Real.EventuallySteady.mono](https://github.com/teorth/analysis/blob/main/Analysis/Section_6_1.lean)
-/
@[path]
private lemma main
  {a: Chapter6.Sequence}
  {ε₁ ε₂: ℝ}
-- given
  (hε: ε₁ ≤ ε₂)
  (hsteady: ε₁.EventuallySteady a) :
-- imply
  ε₂.EventuallySteady a :=
-- proof
  Real.EventuallySteady.mono hε hsteady


-- created on 2026-10-22
