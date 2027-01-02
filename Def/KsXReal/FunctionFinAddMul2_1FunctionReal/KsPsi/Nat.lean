module
public import Def.Real.KsX.FinAddMul2_1.KsPsi.Nat
@[expose] public section
open scoped BoundedContinuousFunction


/-- Superposition operator: `x ↦ ∑ q, g q (inner ψ q x)`. -/
noncomputable def kolmogorovSuperpose (n : ℕ) (ψ : ksPsi n)
    (g : Fin (2 * n + 1) → ℝ →ᵇ ℝ) : C(ksX n, ℝ) where
  toFun x := ∑ q, g q (kolmogorovInner n ψ q x)
  continuous_toFun := by
    apply continuous_finsetSum
    intro q _
    apply Continuous.comp (g q).continuous
    apply continuous_finsetSum
    intro p _
    exact (ψ q p).continuous.comp (continuous_apply p)
