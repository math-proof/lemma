module
public import Mathlib
public import Theorem.Analysis.Misc.UnitsSystem.Part23
public import Mathlib.Algebra.Group.MinimalAxioms
public import Abbrev.Analysis.Misc.SI
public import Instance.UnitsSystem
public import Instance.Module.Rat.Dimensions
@[expose] public section


namespace SI

open UnitsSystem in
abbrev deca {d: Dimensions} (q : Scalar d) : Scalar d := ((10 : ℕ) : ℝ) • q

open UnitsSystem in
abbrev hecto {d: Dimensions} (q : Scalar d) : Scalar d := ((10 : ℕ) : ℝ)^2 • q

open UnitsSystem in
abbrev kilo {d:Dimensions} (q : Scalar d) : Scalar d := ((10 : ℕ) : ℝ)^3 • q

open UnitsSystem in
abbrev mega {d: Dimensions} (q : Scalar d) : Scalar d := ((10 : ℕ) : ℝ)^6 • q

open UnitsSystem in
abbrev giga {d: Dimensions} (q : Scalar d) : Scalar d := ((10 : ℕ) : ℝ)^9 • q

open UnitsSystem in
abbrev tera {d: Dimensions} (q : Scalar d) : Scalar d := ((10 : ℕ) : ℝ)^12 • q

open UnitsSystem in
abbrev peta {d: Dimensions} (q : Scalar d) : Scalar d := ((10 : ℕ) : ℝ)^15 • q

open UnitsSystem in
abbrev exa {d: Dimensions} (q : Scalar d) : Scalar d := ((10 : ℕ) : ℝ)^18 • q

open UnitsSystem in
noncomputable abbrev deci {d: Dimensions} (q : Scalar d) : Scalar d := ((10 : ℕ) : ℝ)^(-1:ℤ) • q

open UnitsSystem in
noncomputable abbrev centi {d: Dimensions} (q : Scalar d) : Scalar d := ((10 : ℕ) : ℝ)^(-2:ℤ) • q

open UnitsSystem in
noncomputable abbrev milli {d: Dimensions} (q : Scalar d) : Scalar d := ((10 : ℕ) : ℝ)^(-3:ℤ) • q

open UnitsSystem in
noncomputable abbrev micro {d: Dimensions} (q : Scalar d) : Scalar d := ((10 : ℕ) : ℝ)^(-6:ℤ) • q

open UnitsSystem in
noncomputable abbrev nano {d: Dimensions} (q : Scalar d) : Scalar d := ((10 : ℕ) : ℝ)^(-9:ℤ) • q

open UnitsSystem in
noncomputable abbrev pico {d: Dimensions} (q : Scalar d) : Scalar d := ((10 : ℕ) : ℝ)^(-12:ℤ) • q

open UnitsSystem in
noncomputable abbrev femto {d: Dimensions} (q : Scalar d) : Scalar d := ((10 : ℕ) : ℝ)^(-15:ℤ) • q

open UnitsSystem in
noncomputable abbrev atto {d: Dimensions} (q : Scalar d) : Scalar d := ((10 : ℕ) : ℝ)^(-18:ℤ) • q

end SI
