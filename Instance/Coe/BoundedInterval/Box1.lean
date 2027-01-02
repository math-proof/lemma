module
public import Def.Analysis.MeasureTheory.Notation.Part2
public import Theorem.Analysis.Section_9_1.Part3
public import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part9
public import Instance.Coe.Box.SetEuclideanSpace'
public import Instance.DecidableEq.Box
public import Abbrev.BoundedInterval.Box1
@[expose] public section


/-- Enables coercion from {name}`BoundedInterval` to {lean}`Box 1`. -/
instance BoundedInterval.inst_coeBox : Coe (BoundedInterval) (Box 1) where
  coe := toBox
