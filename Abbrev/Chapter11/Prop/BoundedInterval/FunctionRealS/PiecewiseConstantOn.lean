module
public import Mathlib
public import Theorem.Analysis.Section_11_1.Part12
public import Theorem.Analysis.Section_11_1
public import Instance.DecidableEq.BoundedInterval
public import Theorem.Analysis.Section_11_1.Part2
public import Instance.Inter.BoundedInterval
public import Instance.Analysis.Section_11_1
public import Instance.Membership.Real.BoundedInterval
public import Structure.Analysis.Section_11_1
public import Instance.Membership.BoundedInterval.PartitionI
public import Instance.Bot.PartitionI
public import Theorem.Analysis.Section_11_1.Part6
public import Theorem.Analysis.Section_11_1.Part7
public import Instance.LE.PartitionI
public import Instance.Max.PartitionI
public import Abbrev.Chapter11.Prop.Partition.FunctionRealS
@[expose] public section


namespace Chapter11

/-- Definition 11.2.5 (Piecewise constant functions I) -/
abbrev PiecewiseConstantOn (f:ℝ → ℝ) (I: BoundedInterval) : Prop := ∃ P : Partition I, PiecewiseConstantWith f P

end Chapter11
