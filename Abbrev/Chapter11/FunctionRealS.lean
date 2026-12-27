module
public import Mathlib
@[expose] public section


namespace Chapter11

open Real in
noncomputable abbrev F_11_9 : ℝ → ℝ := fun x ↦ if x = 0 then 0 else x^2 * sin (1 / x^3)

end Chapter11
