module
public import Def.Chapter11.RnAdd_1.Fin.Nat
@[expose] public section


namespace Chapter11

open scoped SchwartzMap FourierTransform Laplacian BigOperators Pointwise in
/-- The second-order spatial derivative `∂_i²` on tempered distributions. -/
noncomputable def spatialSecondDerivCLM (n : ℕ) (i : Fin n) :
    𝓢'(Rn (n + 1), ℂ) →L[ℂ] 𝓢'(Rn (n + 1), ℂ) :=
  (LineDeriv.lineDerivOpCLM ℂ 𝓢'(Rn (n + 1), ℂ) (spatialDir n i)).comp
    (LineDeriv.lineDerivOpCLM ℂ 𝓢'(Rn (n + 1), ℂ) (spatialDir n i))

end Chapter11
