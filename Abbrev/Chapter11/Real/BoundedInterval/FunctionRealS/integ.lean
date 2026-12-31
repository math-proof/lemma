module
public import Mathlib
public import Theorem.Analysis.Section_9_6
public import Theorem.Analysis.Section_11_2.Part6
public import Theorem.Analysis.Section_11_3
public import Abbrev.Chapter11.Real.BoundedInterval.FunctionRealS.upper_integral
public import Abbrev.Chapter11.Real.BoundedInterval.FunctionRealS.lower_integral
@[expose] public section


namespace Chapter11

/-- Definition 11.3.4 (Riemann integral)
As we permit junk values, the simplest definition for the Riemann integral is the upper integral. -/
noncomputable abbrev integ (f:ℝ → ℝ) (I: BoundedInterval) : ℝ := upper_integral f I

end Chapter11
