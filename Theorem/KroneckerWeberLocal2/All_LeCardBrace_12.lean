module
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.FieldTheory.Galois.Basic
public section


namespace KroneckerWeberLocal2

-- Atlas 38aec033, NumberTheoryI/code/KroneckerWeberLocal2.lean, lines 95–100.
theorem ps5_at_most_12_cyclic_quartic_extensions :
  ∀ (K : Type) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K],
  Nat.card {L : IntermediateField ℚ_[2] K //
    Module.finrank ℚ_[2] L = 4 ∧
    IsGalois ℚ_[2] L ∧
    IsCyclic (L ≃ₐ[ℚ_[2]] L)} ≤ 12 := by sorry

end KroneckerWeberLocal2
