module
public import Abbrev.SI.Type
@[expose] public section


namespace SI

open UnitsSystem in
/-- standard acceleration of gravity -/
noncomputable abbrev g : Acceleration := (9.80665:ℝ) • StandardUnit _

end SI
