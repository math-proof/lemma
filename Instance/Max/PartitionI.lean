module
public import Theorem.Analysis.Section_11_1.Part7
public import Structure.Analysis.Section_11_1
@[expose] public section


namespace Chapter11

open BoundedInterval in
noncomputable instance Partition.instMax (I: BoundedInterval) : Max (Partition I) where
  max P P' := {
    intervals := Finset.image₂ (fun J K ↦ J ∩ K) P.intervals P'.intervals
    exists_unique x hx := by
      choose J _ _ using P.exists_unique _ hx
      choose K _ _ using P'.exists_unique _ hx
      simp at *
      apply ExistsUnique.intro (J ∩ K)
      . simp_all; grind
      simp; grind [mem_inter]
    contains L hL := by
      simp at hL; obtain ⟨ J, hJ, K, hK, rfl ⟩ := hL
      apply P.contains at hJ; apply P'.contains at hK
      simp [subset_iff] at *
      intro w hw
      have hwJK := (BoundedInterval.mem_inter J K w).mp hw
      exact hJ hwJK.1
    }

end Chapter11
