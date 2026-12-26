module
public import Def.Analysis.MeasureTheory.Notation.Part2
public import Theorem.Analysis.Section_9_1.Part3
public import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part5
public import Instance.HasSubset.BoundedInterval
open BoundedInterval


public section

/-- Subset of {name}`BoundedInterval`s is equivalent to subset of their underlying sets. -/
@[simp]
theorem BoundedInterval.subset_iff (I J: BoundedInterval) :
  I ⊆ J ↔ (I:Set ℝ) ⊆ (J:Set ℝ) := by rfl

