module
public import Def.BochnerWanted.Real.Nat
@[expose] public section


/-- Rounded lattice index `m_n(t) = round(t / h_n)`. -/
noncomputable def Fourier.BochnerWanted.bochnerM (t : ℝ) (n : ℕ) : ℤ := round (t / Fourier.BochnerWanted.bochnerH n)
