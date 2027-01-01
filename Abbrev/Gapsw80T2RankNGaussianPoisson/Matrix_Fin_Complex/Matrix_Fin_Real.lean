module
public import Mathlib
@[expose] public section


namespace P2MW.S_NumberField_exists_completedDedekindZeta_package.FLT.Gapsw80T2RankNGaussianPoisson

noncomputable abbrev liftC {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  A.map ((↑) : ℝ → ℂ)

end P2MW.S_NumberField_exists_completedDedekindZeta_package.FLT.Gapsw80T2RankNGaussianPoisson
