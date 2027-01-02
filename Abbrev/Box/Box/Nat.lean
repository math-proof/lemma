module
public import Structure.Analysis.MeasureTheory.Section_1_1_1
@[expose] public section


/-- The d-dimensional unit cube (0,1\]^d. -/
abbrev Box.unit_cube (d:ℕ) : Box d := { side := fun _ ↦ BoundedInterval.Ioc 0 1}
