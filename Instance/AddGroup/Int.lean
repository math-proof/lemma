module
public import Theorem.Analysis.Section_4_1.Part6
@[expose] public section

namespace Section_4_1

instance Int.instAddGroup : AddGroup Int :=
  AddGroup.ofLeftAxioms
    (by
      intro x y z
      obtain ⟨a, b, rfl⟩ := x.eq_diff
      obtain ⟨c, d, rfl⟩ := y.eq_diff
      obtain ⟨e, f, rfl⟩ := z.eq_diff
      simp only [add_eq, eq]
      omega)
    (by
      intro x
      obtain ⟨a, b, rfl⟩ := x.eq_diff
      change (0 —— 0) + (a —— b) = _
      rw [add_eq, Nat.zero_add, Nat.zero_add])
    (by
      intro x
      obtain ⟨a, b, rfl⟩ := x.eq_diff
      change -(a —— b) + (a —— b) = (0 —— 0)
      rw [neg_eq, add_eq, eq]
      omega)

end Section_4_1
