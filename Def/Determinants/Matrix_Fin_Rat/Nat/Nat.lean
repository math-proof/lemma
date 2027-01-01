module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics.Determinants

/-- Shifted Cauchy matrix: entries are 1/(i + offset + j) -/
noncomputable def cauchyMatEvalShifted (n offset : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => ((i : ℚ) + offset + j)⁻¹

end AlgebraicCombinatorics.Determinants
