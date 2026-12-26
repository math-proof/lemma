module
public import Theorem.Analysis.Section_11_1.Part2
public import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part3
@[expose] public section


namespace Chapter11

noncomputable instance BoundedInterval.instInter : Inter BoundedInterval where
  inter I J := (inter I J).choose

end Chapter11

open BoundedInterval

noncomputable instance BoundedInterval.instInter : Inter BoundedInterval where
  inter I J := (inter I J).choose
