module
public import Mathlib
@[expose] public section


namespace P2MW.S_NumberField_exists_completedDedekindZeta_package.FLT.Gapsw80T2RankNGaussianPoisson

noncomputable abbrev rQuad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ := dotProduct v (A.mulVec v)

end P2MW.S_NumberField_exists_completedDedekindZeta_package.FLT.Gapsw80T2RankNGaussianPoisson
