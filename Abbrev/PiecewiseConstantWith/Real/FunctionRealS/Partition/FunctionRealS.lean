module
public import Syntax.Analysis.Section_11_8
@[expose] public section


namespace Chapter11

/-- Definition 11.8.5 (Piecewise constant RS integral). -/
noncomputable abbrev PiecewiseConstantWith.RS_integ (f:ℝ → ℝ) {I: BoundedInterval} (P: Partition I) (α: ℝ → ℝ)   :
  ℝ := ∑ J ∈ P.intervals, constant_value_on f (J:Set ℝ) * α[J]ₗ

end Chapter11
