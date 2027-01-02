module
public import Structure.Analysis.MeasureTheory.Section_1_1_3.Part2
@[expose] public section


abbrev PiecewiseConstantFunction.agreesWith {I: BoundedInterval} (F: PiecewiseConstantFunction I) (f: ℝ → ℝ) : Prop := I.toSet.EqOn f F.f
