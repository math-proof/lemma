module
public import Abbrev.Analysis.Section_11_3
@[expose] public section


namespace Chapter11

/-- Definition 11.3.2 (Upper and lower Riemann integrals ). -/
noncomputable abbrev upper_integral (f:ℝ → ℝ) (I: BoundedInterval) : ℝ :=
  sInf ((PiecewiseConstantOn.integ · I) '' {g | MajorizesOn g f I ∧ PiecewiseConstantOn g I})

end Chapter11
