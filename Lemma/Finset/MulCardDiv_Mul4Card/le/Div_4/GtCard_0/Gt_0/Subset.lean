import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_2_1.Part7
open BoundedInterval


/--
[card_ratio_bound](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_2_1.lean)
-/
@[path]
private lemma main
  {P_nonempty P : Finset α}
  {δ : ℝ}
-- given
  (h₀ : P_nonempty ⊆ P)
  (h₁ : δ > 0)
  (h₂ : P.card > 0) :
-- imply
  P_nonempty.card * (δ / (4 * P.card)) ≤ δ / 4 :=
-- proof
  card_ratio_bound h₀ h₁ h₂


-- created on 2026-10-22
-- updated on 2026-12-30
