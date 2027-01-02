module
public import Def.v1.Atlas.IntroductionToPartialDifferentialEquations.code.CM17.FlowSymmetry
@[expose] public section


namespace ODEFlow

/-- Transformation of the spacetime gradient of a scalar field under a change of
coordinates (Definition 2.0.6):
$\widetilde{\nabla}_\mu \widetilde{\varphi} = (M^{-1})_\mu{}^\alpha \nabla_\alpha \varphi$,
expressed using the Jacobian of $F^{-1}$. -/
noncomputable def transformGradient {n : ℕ} (φ : ScalarField n)
    (Finv : Spacetime n → Spacetime n) (xt : Spacetime n) :
    Fin (n + 1) → ℝ :=
  fun μ => ∑ α : Fin (n + 1),
    jacobian Finv xt α μ * spacetimeGradient φ (Finv xt) α

end ODEFlow
