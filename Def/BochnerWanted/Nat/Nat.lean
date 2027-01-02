module
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
@[expose] public section


/-- Degrees `N_n = (n+1)^2` for the Fejér approximation sequence. -/
noncomputable def Fourier.BochnerWanted.bochnerN (n : ℕ) : ℕ := (n + 1) ^ 2
