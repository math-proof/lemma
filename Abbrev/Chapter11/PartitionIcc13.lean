module
public import Mathlib
public import Abbrev.Analysis.Section_11_1
public import Abbrev.BoundedInterval.Prop.BoundedInterval.BoundedInterval.joins
public import Theorem.Analysis.Section_11_1
public import Theorem.Analysis.Section_11_1.Part6
public import Abbrev.Partition.Partition.Joins.Partition
public import Instance.Bot.PartitionI
@[expose] public section


namespace Chapter11

open BoundedInterval Chapter9 in
noncomputable abbrev P_11_8_6 : Partition (Icc 1 3) :=
  (⊥: Partition (Ico 1 2)).join (⊥ : Partition (Icc 2 3))
  (join_Ico_Icc (by norm_num) (by norm_num) )

end Chapter11
