module
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
@[expose] public section


/-- Step sizes `h_n = 1/(n+1)` for the Fejér approximation sequence. -/
noncomputable def Fourier.BochnerWanted.bochnerH (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
