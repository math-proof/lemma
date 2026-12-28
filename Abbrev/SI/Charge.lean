module
public import Abbrev.SI.Type
@[expose] public section


namespace SI

open UnitsSystem in
abbrev coulomb:Charge := StandardUnit _

open UnitsSystem in
/-- elementary charge -/
noncomputable abbrev e : Charge := (1.602176634 * ((10 : ℕ) : ℝ)^(-19:ℤ)) • StandardUnit _

end SI
