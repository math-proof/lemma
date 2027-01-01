module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
@[expose] public section


namespace MetaMathlibExt

noncomputable def chebyshevWeight : ℝ → ℝ :=
  (fun x : ℝ => Real.sqrt (1 - x ^ 2))⁻¹

end MetaMathlibExt
