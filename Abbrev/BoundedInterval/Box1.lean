module
public import Structure.Analysis.MeasureTheory.Section_1_1_1
@[expose] public section


/-- Lifts a 1-dimensional interval to a 1-dimensional box. -/
@[coe]
abbrev BoundedInterval.toBox (I: BoundedInterval) : Box 1 where
  side := fun _ ↦ I
