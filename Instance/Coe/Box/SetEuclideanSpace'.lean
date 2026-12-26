module
public import Def.Analysis.MeasureTheory.Section_1_1_1.Part3
@[expose] public section


/-- Enables coercion from {lean}`Box d` to {lean}`Set (EuclideanSpace' d)`. -/
instance Box.inst_coeSet {d:ℕ} : Coe (Box d) (Set (EuclideanSpace' d)) where
  coe := toSet
