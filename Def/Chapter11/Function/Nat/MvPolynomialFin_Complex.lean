module
public import Def.v1.Atlas.HighDimensionalStatistics.code.Chapter11.AdvancedResults
@[expose] public section


namespace Chapter11

open scoped SchwartzMap FourierTransform Laplacian BigOperators Pointwise in
/-- The principal symbol operator associated with a polynomial `P` of order `m`,
realised as the Fourier multiplier with symbol the degree-`m` homogeneous component
of `P`. -/
noncomputable def principalSymbolOp {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (m : ℕ) :
    𝓢'(Rn n, ℂ) →L[ℂ] 𝓢'(Rn n, ℂ) :=
  TemperedDistribution.fourierMultiplierCLM ℂ
    (fun ξ => evalPolyAtRn n (MvPolynomial.homogeneousComponent m P) ξ)

end Chapter11
