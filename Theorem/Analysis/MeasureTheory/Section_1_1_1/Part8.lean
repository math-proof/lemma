module
public import Def.Analysis.MeasureTheory.Notation.Part2
public import Theorem.Analysis.Section_9_1.Part3
public import Mathlib
public import Abbrev.Analysis.MeasureTheory.Section_1_1_1
public import Abbrev.BoundedInterval.Real
open BoundedInterval


public section

/-- Length is always non-negative -/
lemma BoundedInterval.length_nonneg (I: BoundedInterval) : 0 ≤ I.length := le_max_right _ _

