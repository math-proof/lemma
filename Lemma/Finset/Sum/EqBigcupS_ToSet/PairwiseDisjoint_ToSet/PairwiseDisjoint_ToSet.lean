import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part14
open BoundedInterval Pointwise Box


/--
[Box.measure_uniq](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_1_1.lean)
-/
@[path]
private lemma main
  {d:ℕ}
  {T₁ T₂: Finset (Box d)}
-- given
  (h₀: (T₁ : Set (Box d)).PairwiseDisjoint Box.toSet)
  (h₁: (T₂ : Set (Box d)).PairwiseDisjoint Box.toSet)
  (h₂: ⋃ B ∈ T₁, B.toSet = ⋃ B ∈ T₂, B.toSet) :
-- imply
  ∑ B ∈ T₁, |B|ᵥ = ∑ B ∈ T₂, |B|ᵥ :=
-- proof
  Box.measure_uniq h₀ h₁ h₂


-- created on 2026-10-22
-- updated on 2026-12-30
