module
public import Abbrev.v1.Atlas.IntroductionToPartialDifferentialEquations.code.CM17.FlowSymmetry
@[expose] public section


namespace ODEFlow

/-- Transformation of a scalar field under a change of coordinates:
$\widetilde{\varphi}(\widetilde{x}) = \varphi(F^{-1}(\widetilde{x}))$
(cf. Definition 2.0.6). -/
def transformScalar {n : ℕ} (φ : ScalarField n)
    (Finv : Spacetime n → Spacetime n) : ScalarField n :=
  fun xt => φ (Finv xt)

end ODEFlow
