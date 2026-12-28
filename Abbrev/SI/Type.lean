module
public import Instance.UnitsSystem
public import Abbrev.SI.Dimensions
@[expose] public section


namespace SI

open UnitsSystem in
abbrev Dimensionless := Scalar (0:Dimensions)

open UnitsSystem in
abbrev Length := Scalar length_unit

open UnitsSystem in
abbrev Mass := Scalar mass_unit

open UnitsSystem in
abbrev Time := Scalar time_unit

open UnitsSystem in
abbrev Current := Scalar current_unit

open UnitsSystem in
abbrev Temperature := Scalar temperature_unit

open UnitsSystem in
abbrev Amount := Scalar amount_unit

open UnitsSystem in
abbrev Intensity := Scalar intensity_unit

open UnitsSystem in
abbrev Speed := Scalar speed_unit

open UnitsSystem in
abbrev Acceleration := Scalar acceleration_unit

open UnitsSystem in
abbrev Momentum := Scalar momentum_unit

open UnitsSystem in
abbrev Energy := Scalar energy_unit

open UnitsSystem in
abbrev Force := Scalar force_unit

open UnitsSystem in
abbrev Frequency := Scalar frequency_unit

open UnitsSystem in
abbrev Pressure := Scalar pressure_unit

open UnitsSystem in
abbrev Power := Scalar power_unit

open UnitsSystem in
abbrev Charge := Scalar charge_unit

open UnitsSystem in
abbrev Voltage := Scalar voltage_unit

open UnitsSystem in
abbrev Capacitance := Scalar capacitance_unit

open UnitsSystem in
abbrev Resistance := Scalar resistance_unit

open UnitsSystem in
abbrev Inductance := Scalar inductance_unit

open UnitsSystem in
abbrev MagneticFlux := Scalar magnetic_flux_unit

open UnitsSystem in
abbrev MagneticFluxDensity := Scalar magnetic_flux_density_unit

end SI
