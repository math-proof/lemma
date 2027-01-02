module
public import Def.Real.Nat
public import Def.KsXReal.FunctionFinAddMul2_1FunctionReal.KsPsi.Nat
@[expose] public section
open scoped BoundedContinuousFunction


/-- Good set of inner families for `f`: those admitting a bounded outer
family `g` with `‖f - T g‖ < θ‖f‖`. -/
noncomputable def kolmogorovGoodSet (n : ℕ) (f : C(ksX n, ℝ)) : Set (ksPsi n) :=
  {ψ | ∃ g : Fin (2 * n + 1) → ℝ →ᵇ ℝ,
    (∀ q, ‖g q‖ ≤ ‖f‖ / ((n : ℝ) + 1))
      ∧ ‖f - kolmogorovSuperpose n ψ g‖ < ksTheta n * ‖f‖}
