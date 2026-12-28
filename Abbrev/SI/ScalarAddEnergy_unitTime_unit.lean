module
public import Abbrev.SI.Dimensions
@[expose] public section


namespace SI

open UnitsSystem in
/-- Planck's constant -/
noncomputable abbrev h : Scalar (energy_unit + time_unit) := (6.62607015 * ((10 : ℕ) : ℝ)^(-34:ℤ)) • StandardUnit _

end SI
