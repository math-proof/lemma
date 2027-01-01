module
public import Abbrev.Analysis.Section_11_2
@[expose] public section


namespace Chapter11

noncomputable abbrev constant_value_on (f:ℝ → ℝ) (X: Set ℝ) : ℝ := constant_value (fun x : X ↦ f ↑x)

end Chapter11
