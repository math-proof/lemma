module
public import Def.MeasureTheory.Integral.IntervalIntegral.Integrals.Part4
@[expose] public section


/-- `Tensor ℝ s` is finite-dimensional over `ℝ` (via `equivFinArrowL`). -/
instance : FiniteDimensional ℝ (Tensor ℝ s) :=
  FiniteDimensional.of_injective
    (Tensor.equivFinArrowL ℝ s).toLinearMap
    (Tensor.equivFinArrow ℝ s).injective
