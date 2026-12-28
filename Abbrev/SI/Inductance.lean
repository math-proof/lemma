module
public import Abbrev.SI.Type
@[expose] public section


namespace SI

open UnitsSystem in
abbrev henry:Inductance := StandardUnit _

open UnitsSystem in
/-- vacuum permeability -/
noncomputable abbrev μ₀ : Inductance := (4 * Real.pi * ((10 : ℕ) : ℝ)^(-7:ℤ)) • StandardUnit _

end SI
