module
public import Abbrev.PiecewiseConstantOn.Real.BoundedInterval.FunctionRealS
@[expose] public section


namespace Chapter11

noncomputable abbrev PiecewiseConstantOn.integ' {f:ℝ → ℝ} {I: BoundedInterval} (_:PiecewiseConstantOn f I) := integ f I

end Chapter11
