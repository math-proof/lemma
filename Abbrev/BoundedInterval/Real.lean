module
public import Abbrev.Analysis.Section_11_1
@[expose] public section


namespace Chapter11

abbrev BoundedInterval.length (I: BoundedInterval) : ℝ := max (I.b - I.a) 0

end Chapter11
