module
public import Abbrev.Analysis.Section_11_1
public import Abbrev.BoundedInterval.Prop.BoundedInterval.BoundedInterval.joins
public import Theorem.Analysis.Section_11_1
public import Theorem.Analysis.Section_11_1.Part6
public import Abbrev.Partition.Partition.Joins.Partition
public import Instance.Bot.PartitionI
public import Mathlib
public import Theorem.Analysis.Section_11_1.Part11
public import Abbrev.Partition.Partition
@[expose] public section


namespace Chapter11

open BoundedInterval in
noncomputable abbrev P_11_2_12 : Partition (Icc 1 4) :=
  ((⊥: Partition (Ico 1 3)).join (⊥ : Partition (Icc 3 3))
  (join_Ico_Icc (by norm_num) (by norm_num) )).join
  (⊥: Partition (Ioc 3 4))
  (join_Icc_Ioc (by norm_num) (by norm_num))

open BoundedInterval in
noncomputable abbrev P_11_2_12' : Partition (Icc 1 4) :=
  ((((⊥: Partition (Ico 1 2)).join (⊥ : Partition (Ico 2 3))
  (join_Ico_Ico (by norm_num) (by norm_num) )).join
  (⊥: Partition (Icc 3 3))
  (join_Ico_Icc (by norm_num) (by norm_num))).join
  (⊥: Partition (Ioc 3 4))
  (join_Icc_Ioc (by norm_num) (by norm_num))).add_empty

end Chapter11
