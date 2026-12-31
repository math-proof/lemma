import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_3.Part4
open BoundedInterval RiemannIntegrable
@[path]
private lemma main
  {f: ℝ → ℝ}
  {I: BoundedInterval}
-- given
  (h: RiemannIntegrableOn f I) :
-- imply
  ∃ M, ∀ x ∈ I, |f x| ≤ M :=
-- proof
  RiemannIntegrable.bounded h


-- created on 2026-10-22
-- updated on 2026-12-31
