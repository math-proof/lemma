module
public import Mathlib
public import Mathlib.Algebra.Field.Power
public import Theorem.Analysis.Section_7_2.Part2
public import Abbrev.Series.Real.Int
@[expose] public section


namespace Chapter7

abbrev Series.convergesTo (s : Series) (L:ℝ) : Prop := Filter.atTop.Tendsto (s.«partial») (nhds L)

end Chapter7
