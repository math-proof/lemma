import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Misc.Probability
open ProbabilityTheory ProbabilityTheory.FinitelyAdditive


/--
[mono](https://github.com/teorth/analysis/blob/main/Analysis/Misc/Probability.lean)
-/
@[path]
private lemma main
  [BooleanAlgebra A] [BooleanAlgebra A']
  {P: FinitelyAdditive A}
  {P': FinitelyAdditive A'}
  {E F:A}
-- given
  (h₀: E ≤ F) :
-- imply
  P E ≤ P F :=
-- proof
  ProbabilityTheory.FinitelyAdditive.mono P h₀


-- created on 2026-10-22
-- updated on 2026-12-31
