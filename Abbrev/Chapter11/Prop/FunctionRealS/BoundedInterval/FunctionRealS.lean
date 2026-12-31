module
public import Abbrev.Chapter11.Real.FunctionRealS.BoundedInterval.FunctionRealS
@[expose] public section


namespace Chapter11

open BoundedInterval Chapter9 in
noncomputable abbrev RS_IntegrableOn (f:ℝ → ℝ) (I: BoundedInterval) (α: ℝ → ℝ) : Prop :=
  BddOn f I ∧ lower_RS_integral f I α = upper_RS_integral f I α

end Chapter11
