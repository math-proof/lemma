module
public import Mathlib.Analysis.Matrix.Normed
@[expose] public section


noncomputable def MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrixWanted.fundMatrix_detDifferential
    {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M (σ j) j) * N (σ i) i
