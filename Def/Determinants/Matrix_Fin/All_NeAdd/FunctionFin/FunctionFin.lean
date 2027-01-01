module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics.Determinants

/-- The Cauchy matrix with entries 1/(xᵢ + yⱼ).
    Label: thm.det.cauchy -/
def cauchyMat {K : Type*} [Field K] {n : ℕ} (x y : Fin n → K)
    (_h : ∀ i j, x i + y j ≠ 0) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => (x i + y j)⁻¹

end AlgebraicCombinatorics.Determinants
