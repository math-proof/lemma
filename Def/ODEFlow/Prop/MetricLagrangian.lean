module
public import Def.ODEFlow.ScalarField.FunctionSpacetimeS.ScalarField
public import Def.ODEFlow.FunctionFinAdd_1Real.Spacetime.FunctionSpacetimeS.ScalarField
public import Def.ODEFlow.Metric.FunctionSpacetimeS.Metric
public import Def.ODEFlow.Type.Nat
@[expose] public section


namespace ODEFlow

/-- A Lagrangian $\mathcal{L}(\varphi, \nabla \varphi, m)$ is coordinate invariant
(Definition 2.0.7) if for every smooth diffeomorphism $\Psi$ and every scalar field
$\varphi$ and metric $m$, the value $\mathcal{L}$ evaluated on the original fields at
$x$ equals $\mathcal{L}$ evaluated on the transformed fields at $\widetilde{x} = \Psi(x)$. -/
noncomputable def IsCoordinateInvariant {n : ℕ} (L : MetricLagrangian n) : Prop :=
  ∀ (Fmap Finv : Spacetime n → Spacetime n),
    (∀ x, Finv (Fmap x) = x) →
    (∀ xt, Fmap (Finv xt) = xt) →
    ContDiff ℝ ⊤ Fmap →
    ContDiff ℝ ⊤ Finv →
    ∀ (φ : ScalarField n) (m : Metric n) (x : Spacetime n),
      let xt := Fmap x
      L (φ x) (spacetimeGradient φ x) (m x) =
      L (transformScalar φ Finv xt)
        (transformGradient φ Finv xt)
        (transformMetric m Finv xt)

end ODEFlow
