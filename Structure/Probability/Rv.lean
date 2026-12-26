module

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Lemma.Measure.Count.eq.ProdCountS
public import Class.Probability.Rv
public import Instance.Probability.Rv
public import Instance.CountableMeasure.FunctionFin
public import Instance.CountableMeasure.Prod
public section

open MeasureTheory


/--
[sympy.Distribution](https://github.com/sympy/sympy/blob/master/sympy/stats/rv.py)

`π` is the state / probability measure; `ρ` is the density w.r.t. `ReferenceMeasure`.
-/
structure Distribution
    {Ω α : Type*}
    [MeasurableSpace Ω]
    [ReferenceMeasure α]
    (π : Measure Ω)
    (ρ : α → ENNReal) where
  measurable_density : Measurable ρ


