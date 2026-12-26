module
public import Theorem.Analysis.Section_11_1.Part6
@[expose] public section


namespace Chapter11

instance BoundedInterval.instTrans : IsTrans BoundedInterval (· ⊆ ·) where
  trans I J K hIJ hJK := by grind [subset_iff]

end Chapter11
