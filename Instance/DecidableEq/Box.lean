module
public import Structure.Analysis.MeasureTheory.Section_1_1_1
@[expose] public section
open Classical in


/-- This is to make {name}`Finset`s of {name}`Box`es work properly. -/
noncomputable instance Box.decidableEq {d:ℕ} : DecidableEq (Box d) :=
  fun a b => decidable_of_iff (a.side = b.side) ⟨Box.ext, fun h => h ▸ rfl⟩
