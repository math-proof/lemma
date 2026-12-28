module
public import Abbrev.SI.Type
public import Abbrev.SI.Scalar.Scalar
@[expose] public section


namespace SI

open UnitsSystem in
abbrev kilogram:Mass := StandardUnit _

noncomputable abbrev gram:Mass := milli kilogram

end SI
