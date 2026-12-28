module
public import Abbrev.SI.Type
@[expose] public section


namespace SI

open UnitsSystem in
/-- speed of light in vacuum -/
abbrev c : Speed := 299792458 • StandardUnit _

end SI
