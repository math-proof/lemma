module
public import Mathlib
public import Theorem.Analysis.Section_9_6
public import Theorem.Analysis.Section_11_2.Part6
public import Theorem.Analysis.Section_11_3
public import Abbrev.Chapter11.Real.BoundedInterval.FunctionRealS.upper_integral
public import Abbrev.Chapter11.Real.BoundedInterval.FunctionRealS.lower_integral
@[expose] public section


namespace Chapter11

open BoundedInterval Chapter9 in
noncomputable abbrev IntegrableOn (f:ℝ → ℝ) (I: BoundedInterval) : Prop :=
  BddOn f I ∧ lower_integral f I = upper_integral f I

end Chapter11
