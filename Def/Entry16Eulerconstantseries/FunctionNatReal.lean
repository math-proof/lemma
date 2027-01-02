module
public import Def.Analysis.SpecialFunctions.Part1Ch8Entry16EulerConstantSeries
@[expose] public section


noncomputable def Ramanujan.Part1Ch8.Entry16Eulerconstantseries.err : ℕ → ℝ := fun n => Ramanujan.Part1Ch8.Entry16Eulerconstantseries.Hsum n - Real.log ((n : ℝ)) - Real.eulerMascheroniConstant
