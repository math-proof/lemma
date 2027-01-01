module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics.Determinants

/-- The Cauchy matrix over ℚ with specific values x_i = i, y_j = m + j -/
noncomputable def cauchyMatEval (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i j => ((i : ℚ) + m + j)⁻¹

/-- The diagonal matrix over ℚ -/
def evalDiagMat (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.diagonal fun i => ∏ k : Fin m, ((i : ℚ) + m + k)

end AlgebraicCombinatorics.Determinants
