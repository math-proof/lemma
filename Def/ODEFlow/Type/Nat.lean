module
public import Mathlib
@[expose] public section


namespace ODEFlow

/-- A Lagrangian as a function of $(\varphi, \nabla \varphi, m)$:
the scalar field value, its gradient, and the metric components. -/
noncomputable def MetricLagrangian (n : ℕ) :=
  ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → Fin (n + 1) → ℝ) → ℝ

end ODEFlow
