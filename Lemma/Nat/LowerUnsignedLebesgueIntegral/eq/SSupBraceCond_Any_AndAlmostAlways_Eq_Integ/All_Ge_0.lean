import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_3_3
open LowerUnsignedLebesgueIntegral


/--
[LowerUnsignedLebesgueIntegral.eq](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_3_3.lean)
-/
@[path]
private lemma main
  {d:ℕ}
  {f: EuclideanSpace' d → EReal}
-- given
  (h₀ : ∀ x, f x ≥ 0) :
-- imply
  LowerUnsignedLebesgueIntegral f =
    sSup { R | ∃ g: EuclideanSpace' d → EReal, ∃ hg: UnsignedSimpleFunction g, (AlmostAlways (fun x ↦ g x ≤ f x)) ∧ R = hg.integ} :=
-- proof
  LowerUnsignedLebesgueIntegral.eq h₀


-- created on 2026-10-22
-- updated on 2027-01-01
