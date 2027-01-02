module
public import Def.Analysis.Fourier.Bochner
public import Def.BochnerWanted.Nat.Nat
public import Def.BochnerWanted.Real.Nat
@[expose] public section


namespace Fourier.BochnerWanted

open MeasureTheory Complex in
/-- Approximation sequence `ν_n = bochnerApprox f h_n N_n`. -/
noncomputable def bochnerSeq (f : ℝ → ℂ) (n : ℕ) : Measure ℝ :=
  bochnerApprox f (bochnerH n) (bochnerN n)

end Fourier.BochnerWanted
