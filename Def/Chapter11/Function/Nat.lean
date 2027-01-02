module
public import Def.Chapter11.RnAdd_1.Nat
public import Def.Chapter11.Function.Fin.Nat
@[expose] public section


namespace Chapter11

open scoped SchwartzMap FourierTransform Laplacian BigOperators Pointwise in
/-- The time-derivative operator `∂_t` on tempered distributions over `ℝⁿ⁺¹`. -/
noncomputable def timeDerivCLM (n : ℕ) : 𝓢'(Rn (n + 1), ℂ) →L[ℂ] 𝓢'(Rn (n + 1), ℂ) :=
  LineDeriv.lineDerivOpCLM ℂ 𝓢'(Rn (n + 1), ℂ) (timeDir n)

open scoped SchwartzMap FourierTransform Laplacian BigOperators Pointwise in
/-- The spatial Laplacian `Δ = ∑_i ∂_i²` acting in the first `n` coordinates. -/
noncomputable def spatialLaplacianCLM (n : ℕ) : 𝓢'(Rn (n + 1), ℂ) →L[ℂ] 𝓢'(Rn (n + 1), ℂ) :=
  ∑ i : Fin n, spatialSecondDerivCLM n i

open scoped SchwartzMap FourierTransform Laplacian BigOperators Pointwise in
/-- The heat operator `∂_t + Δ_x` on tempered distributions over `ℝⁿ⁺¹`. -/
noncomputable def heatOp (n : ℕ) : 𝓢'(Rn (n + 1), ℂ) →L[ℂ] 𝓢'(Rn (n + 1), ℂ) :=
  timeDerivCLM n + spatialLaplacianCLM n

end Chapter11
