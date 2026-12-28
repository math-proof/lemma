module
public import Abbrev.SI.Type
@[expose] public section


namespace SI

open UnitsSystem in
abbrev mole:Amount := StandardUnit _

open UnitsSystem in
/-- Avogadro's number -/
noncomputable abbrev N_A : Amount := (6.02214076 * ((10 : ℕ) : ℝ)^(23:ℤ)) • StandardUnit _

end SI
