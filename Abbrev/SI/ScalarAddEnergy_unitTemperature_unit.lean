module
public import Abbrev.SI.Dimensions
@[expose] public section


namespace SI

open UnitsSystem in
/-- Boltzmann constant -/
noncomputable abbrev k : Scalar (energy_unit + temperature_unit) := (1.380649 * ((10 : ℕ) : ℝ)^(-23:ℤ)) • StandardUnit _

end SI
