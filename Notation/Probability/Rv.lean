module

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Def.Distribution.Measure
public import Def.Distribution.Function_ENNReal
public import Abbrev.Prop.Measure.Measure.Function

public section

open MeasureTheory


-- Bare `x ~ D` (density-form) removed: use `x ∼[π] μ` / `HasLaw x μ π` instead.
