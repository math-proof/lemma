module
public import Def.Set.Set
open Chapter3


/-- Membership in the power set, Exercise 3.4.6 (i). -/
@[simp]
public theorem Chapter3.SetTheory.Set.mem_powerset [SetTheory] {X : Chapter3.Set} (x : Object) :
  x ∈ powerset X ↔ ∃ Y : Chapter3.Set, x = Y ∧ Y ⊆ X := by
  classical
  unfold powerset
  rw [replacement_axiom]
  constructor
  ·
    rintro ⟨_, f, _, rfl⟩
    exact ⟨_, rfl, (subset_def _ _).2 fun _ h => specification_axiom h⟩
  ·
    rintro ⟨Y, rfl, hY⟩
    let f (a : X) : ({0, 1} : Chapter3.Set) :=
      ⟨if a.val ∈ Y then 1 else 0, by split <;> simp [mem_singleton]⟩
    refine ⟨⟨f, (powerset_axiom _).2 ⟨f, rfl⟩⟩, f, rfl, ?_⟩
    congr 1
    ext a
    rw [specification_axiom'']
    have h01 : (0 : Object) ≠ 1 := fun h => Nat.zero_ne_one ((Object.natCast_inj 0 1).mp h)
    if ha : a ∈ Y then
      exact iff_of_true ha ⟨(subset_def _ _).1 hY a ha, by simp [f, ha]⟩
    else
      simp [f, ha, h01]
