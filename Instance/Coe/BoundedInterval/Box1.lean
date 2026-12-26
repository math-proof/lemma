module
public import Abbrev.Analysis.MeasureTheory.Section_1_1_1.Part3
@[expose] public section


/-- Enables coercion from {name}`BoundedInterval` to {lean}`Box 1`. -/
instance BoundedInterval.inst_coeBox : Coe (BoundedInterval) (Box 1) where
  coe := toBox
