module
public import Abbrev.PiecewiseConstantWith.Real.FunctionRealS.Partition.FunctionRealS
@[expose] public section


namespace Chapter11

open Classical in
noncomputable abbrev PiecewiseConstantOn.RS_integ (f:ℝ → ℝ) (I: BoundedInterval) (α:ℝ → ℝ):
  ℝ := if h: PiecewiseConstantOn f I then PiecewiseConstantWith.RS_integ f h.choose α else 0

end Chapter11
