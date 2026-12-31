import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Misc.Probability
open ProbabilityTheory ProbabilityTheory.FinitelyAdditive


/--
[ge_eq_add_diff](https://github.com/teorth/analysis/blob/main/Analysis/Misc/Probability.lean)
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
  P F = P (F \ E) + P E :=
-- proof
  ProbabilityTheory.FinitelyAdditive.ge_eq_add_diff P h₀


-- created on 2026-10-22
-- updated on 2026-12-31
