module
public import Mathlib
public import Instance.Analysis.Section_11_1
public import Instance.Membership.Real.BoundedInterval
@[expose] public section


namespace Chapter11

instance BoundedInterval.instSubset : HasSubset BoundedInterval where
  Subset I J := ∀ x, x ∈ I → x ∈ J

end Chapter11

instance BoundedInterval.instSubset : HasSubset BoundedInterval where
  Subset I J := ∀ x, x ∈ I → x ∈ J
