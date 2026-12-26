module
public import Structure.Analysis.Section_11_1
@[expose] public section


namespace Chapter11

open BoundedInterval in
instance Partition.instBot (I: BoundedInterval) : Bot (Partition I) where
  bot := {
    intervals := {I}
    exists_unique x hx := by apply ExistsUnique.intro I <;> grind
    contains := by grind [subset_iff]
    }

end Chapter11
