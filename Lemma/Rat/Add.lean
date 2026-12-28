import Mathlib
import Initialize.Tactic.Attr.Basic
import Abbrev.SI.Length
import Abbrev.SI.Mass
import Abbrev.SI.Time
import Abbrev.SI.Current
import Abbrev.SI.Temperature
import Abbrev.SI.Amount
import Abbrev.SI.Intensity
import Abbrev.SI.Energy
import Abbrev.SI.Force
import Abbrev.SI.Frequency
import Abbrev.SI.Pressure
import Abbrev.SI.Power
import Abbrev.SI.Charge
import Abbrev.SI.Voltage
import Abbrev.SI.Capacitance
import Abbrev.SI.Resistance
import Abbrev.SI.Inductance
import Abbrev.SI.MagneticFlux
import Abbrev.SI.MagneticFluxDensity
import Abbrev.SI.Speed
import Abbrev.SI.ScalarAddEnergy_unitTime_unit
import Abbrev.SI.Acceleration
import Abbrev.SI.ScalarAddEnergy_unitTemperature_unit
open Rat


/--
[Rat.add_eq](https://github.com/teorth/analysis/blob/main/Analysis/Misc/SI.lean)
-/
@[path]
private lemma main
  {q r:ℚ} :
-- imply
  Rat.add q r = q + r :=
-- proof
  Rat.add_eq q r


-- created on 2026-10-22
