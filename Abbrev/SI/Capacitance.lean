module
public import Abbrev.SI.Type
@[expose] public section


namespace SI

open UnitsSystem in
abbrev farad:Capacitance := StandardUnit _

open UnitsSystem in
/-- vacuum permittivity -/
noncomputable abbrev ε₀ : Capacitance := (8.854187817 * ((10 : ℕ) : ℝ)^(-12:ℤ)) • StandardUnit _

end SI
