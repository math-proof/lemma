module
public import Mathlib
public import Abbrev.SI.Length
public import Abbrev.SI.Mass
public import Abbrev.SI.Time
public import Abbrev.SI.Current
public import Abbrev.SI.Temperature
public import Abbrev.SI.Amount
public import Abbrev.SI.Intensity
public import Abbrev.SI.Energy
public import Abbrev.SI.Force
public import Abbrev.SI.Frequency
public import Abbrev.SI.Pressure
public import Abbrev.SI.Power
public import Abbrev.SI.Charge
public import Abbrev.SI.Voltage
public import Abbrev.SI.Capacitance
public import Abbrev.SI.Resistance
public import Abbrev.SI.Inductance
public import Abbrev.SI.MagneticFlux
public import Abbrev.SI.MagneticFluxDensity
public import Abbrev.SI.Speed
public import Abbrev.SI.ScalarAddEnergy_unitTime_unit
public import Abbrev.SI.Acceleration
public import Abbrev.SI.ScalarAddEnergy_unitTemperature_unit


public section

/- This is needed to keep dimensions such as `Length` and `Speed * Time` defeq to each other -/
namespace SI

open UnitsSystem

unseal Rat.add Rat.mul Rat.sub Rat.inv

variable (m:Mass) (v:Speed) (F:Force) (p:Momentum) (E:Energy) (h:Length) (t:Time) (a:Acceleration)

abbrev half_frequency_unit := (1/2:ℚ) • frequency_unit

abbrev SqrtFrequency := Scalar half_frequency_unit

abbrev sqrt_hertz:SqrtFrequency := StandardUnit _

abbrev NNTemperature := { T:Temperature // T ≥ 0 }

end SI
