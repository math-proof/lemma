module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
@[expose] public section
open Real TensorProduct Module


namespace DehnInvariant

abbrev DehnGroup := ℝ ⊗[ℤ] (AddCircle (2 * π))

end DehnInvariant
