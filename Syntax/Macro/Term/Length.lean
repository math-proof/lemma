module
public import Def.Analysis.MeasureTheory.Notation.Part2
public import Mathlib
public import Abbrev.Analysis.MeasureTheory.Section_1_1_1
public import Abbrev.BoundedInterval.Real
public meta section


/-- Using ||ₗ subscript here to not override || -/
macro:max atomic("|" noWs) a:term noWs "|ₗ" : term => `(BoundedInterval.length $a)
