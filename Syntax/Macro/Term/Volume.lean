module
public import Def.Analysis.MeasureTheory.Notation.Part2
public import Theorem.Analysis.Section_9_1.Part3
public import Mathlib
public import Abbrev.Analysis.MeasureTheory.Section_1_1_1
public import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part10
public import Abbrev.Box.Real
public meta section


/-- Using ||ᵥ subscript here to not override || -/
macro:max atomic("|" noWs) a:term noWs "|ᵥ" : term => `(Box.volume $a)
