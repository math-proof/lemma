module

public import Def.Analysis.MeasureTheory.Notation.Part2
public import Abbrev.Analysis.MeasureTheory.Section_1_1_1.Part4

public meta section


/-- Using ||ᵥ subscript here to not override || -/
macro:max atomic("|" noWs) a:term noWs "|ᵥ" : term => `(Box.volume $a)

