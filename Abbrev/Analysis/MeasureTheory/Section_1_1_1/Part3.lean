module
public import Def.Analysis.MeasureTheory.Notation.Part2
public import Theorem.Analysis.Section_9_1.Part3
public import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part9
public import Instance.Coe.Box.SetEuclideanSpace'
public import Instance.DecidableEq.Box
open BoundedInterval


public section

/-- Lifts a 1-dimensional interval to a 1-dimensional box. -/
@[coe]
abbrev BoundedInterval.toBox (I: BoundedInterval) : Box 1 where
  side := fun _ ↦ I

