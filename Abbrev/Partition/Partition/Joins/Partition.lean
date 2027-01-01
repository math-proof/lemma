module
public import Instance.DecidableEq.BoundedInterval
public import Structure.Analysis.Section_11_1
public import Theorem.Analysis.Section_11_1.Part4
@[expose] public section


namespace Chapter11

open Chapter11.BoundedInterval in
noncomputable abbrev Partition.join {I J K:BoundedInterval} (P: Partition I) (Q: Partition J) (h: K.joins I J) : Partition K
:=
{
  intervals := P.intervals ∪ Q.intervals
  exists_unique x hx := by
    have disj (hi : x ∈ I) (hj : x ∈ J) : False := by
      have both : x ∈ (I : Set ℝ) ∩ (J : Set ℝ) := ⟨hi, hj⟩
      rw [h.1] at both
      exact both
    rw [mem_iff, h.2.1] at hx
    rcases hx with hi | hj
    · obtain ⟨L, ⟨hL, hxL⟩, hu⟩ := P.exists_unique x hi
      refine ⟨L, ⟨Finset.mem_union_left _ hL, hxL⟩, ?_⟩
      rintro M ⟨hm, hxm⟩
      rcases Finset.mem_union.mp hm with hp | hq
      · exact hu M ⟨hp, hxm⟩
      · exact (disj hi ((M.subset_iff J).mp (Q.contains M hq) hxm)).elim
    · obtain ⟨L, ⟨hL, hxL⟩, hu⟩ := Q.exists_unique x hj
      refine ⟨L, ⟨Finset.mem_union_right _ hL, hxL⟩, ?_⟩
      rintro M ⟨hm, hxm⟩
      rcases Finset.mem_union.mp hm with hp | hq
      · exact (disj ((M.subset_iff I).mp (P.contains M hp) hxm) hj).elim
      · exact hu M ⟨hq, hxm⟩
  contains L hL := by
    rw [subset_iff, h.2.1]
    rcases Finset.mem_union.mp hL with hp | hq
    · exact ((L.subset_iff I).mp (P.contains L hp)).trans Set.subset_union_left
    · exact ((L.subset_iff J).mp (Q.contains L hq)).trans Set.subset_union_right
}

end Chapter11
