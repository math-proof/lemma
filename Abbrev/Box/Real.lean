module
public import Structure.Analysis.MeasureTheory.Section_1_1_1
@[expose] public section


/-- Definition 1.1.1 (boxes): The volume of a box is the product of its side lengths. -/
abbrev Box.volume {d:ℕ} (B: Box d) : ℝ := ∏ i, |B.side i|ₗ
