module
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.FieldTheory.Galois.Basic
public section


namespace KroneckerWeberLocal2

-- Atlas 38aec033, NumberTheoryI/code/KroneckerWeberLocal2.lean, lines 78–80.
theorem ps4_at_most_7_quadratic_extensions :
  ∀ (K : Type) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K],
  Nat.card {L : IntermediateField ℚ_[2] K // Module.finrank ℚ_[2] L = 2} ≤ 7 := by sorry

end KroneckerWeberLocal2
