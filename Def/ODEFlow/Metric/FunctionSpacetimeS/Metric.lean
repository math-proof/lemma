module
public import Def.v1.Atlas.IntroductionToPartialDifferentialEquations.code.CM17.FlowSymmetry
@[expose] public section


namespace ODEFlow

/-- Transformation of a metric under a change of coordinates (Definition 2.0.6):
$\widetilde{m}_{\mu\nu} = (M^{-1})_\mu{}^\alpha (M^{-1})_\nu{}^\beta m_{\alpha\beta}$,
expressed using the Jacobian of $F^{-1}$. -/
noncomputable def transformMetric {n : ℕ} (m : Metric n)
    (Finv : Spacetime n → Spacetime n) : Metric n :=
  fun xt μ ν => ∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
    jacobian Finv xt α μ * jacobian Finv xt β ν * m (Finv xt) α β

end ODEFlow
