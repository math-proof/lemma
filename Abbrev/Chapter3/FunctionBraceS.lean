module
public import Abbrev.Analysis.Section_3_1_api
@[expose] public section


namespace Chapter3

/-- Example 3.4.9 -/
abbrev f_3_4_9_a [SetTheory] : ({4,7}:Set) → ({0,1}:Set) := fun x ↦ ⟨ 0, by simp [SetTheory.Set.mem_singleton] ⟩

open Classical in
noncomputable abbrev f_3_4_9_b [SetTheory] : ({4,7}:Set) → ({0,1}:Set) :=
  fun x ↦ if x.val = 4 then ⟨ 0, by simp [SetTheory.Set.mem_singleton] ⟩ else ⟨ 1, by simp [SetTheory.Set.mem_singleton] ⟩

open Classical in
noncomputable abbrev f_3_4_9_c [SetTheory] : ({4,7}:Set) → ({0,1}:Set) :=
  fun x ↦ if x.val = 4 then ⟨ 1, by simp [SetTheory.Set.mem_singleton] ⟩ else ⟨ 0, by simp [SetTheory.Set.mem_singleton] ⟩

abbrev f_3_4_9_d [SetTheory] : ({4,7}:Set) → ({0,1}:Set) := fun x ↦ ⟨ 1, by simp [SetTheory.Set.mem_singleton] ⟩

end Chapter3
