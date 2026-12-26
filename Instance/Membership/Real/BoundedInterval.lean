module
public import Instance.Analysis.Section_11_1
public import Instance.Analysis.MeasureTheory.Section_1_1_1
@[expose] public section


namespace Chapter11

instance BoundedInterval.instMembership : Membership ℝ BoundedInterval where
  mem I x := x ∈ (I:Set ℝ)

end Chapter11

instance BoundedInterval.instMembership : Membership ℝ BoundedInterval where
  mem I x := x ∈ (I:Set ℝ)
