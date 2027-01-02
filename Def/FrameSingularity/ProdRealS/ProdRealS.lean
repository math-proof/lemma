module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
@[expose] public section


namespace FrameSingularity

noncomputable def dTheta (p : ℝ × ℝ) : ℝ × ℝ :=
  (-(p.2) / (p.1 ^ 2 + p.2 ^ 2), p.1 / (p.1 ^ 2 + p.2 ^ 2))

end FrameSingularity
