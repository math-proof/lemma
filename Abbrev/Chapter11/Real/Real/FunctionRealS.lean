module
public import Abbrev.Analysis.Section_11_8
@[expose] public section


namespace Chapter11

noncomputable abbrev jump (f: ℝ → ℝ) (x₀:ℝ) : ℝ :=
  right_lim f x₀ - left_lim f x₀

end Chapter11
