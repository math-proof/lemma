import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_4_3.Part4
open FinitelyAdditiveMeasure


/--
[FinitelyAdditiveMeasure.isCountablyAdditive_restrict_alg](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_4_3.lean)
-/
@[path]
private lemma main
  {B B': ConcreteSigmaAlgebra X}
  {μ: CountablyAdditiveMeasure B}
-- given
  (h₀: B' ≤ B) :
-- imply
  (μ.toFinitelyAdditiveMeasure.restrict_alg h₀).isCountablyAdditive :=
-- proof
  FinitelyAdditiveMeasure.isCountablyAdditive_restrict_alg μ h₀


-- created on 2026-10-22
-- updated on 2027-01-01
