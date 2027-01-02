module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
@[expose] public section
open Real TensorProduct Module


noncomputable def DehnInvariant.tetrahedralAngle : ℝ := arccos (1 / 3)
