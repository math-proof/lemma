module
public import Mathlib
public import Abbrev.BoundedInterval.Real
public import Instance.Analysis.Section_11_1
@[expose] public section


namespace Chapter11

abbrev BoundedInterval.joins (K I J: BoundedInterval) : Prop := (I:Set ℝ) ∩ (J:Set ℝ) = ∅
  ∧ (K:Set ℝ) = (I:Set ℝ) ∪ (J:Set ℝ) ∧ K.length = I.length + J.length

end Chapter11
