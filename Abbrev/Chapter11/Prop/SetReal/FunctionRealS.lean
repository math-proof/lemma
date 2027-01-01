module
public import Abbrev.Analysis.Section_11_2
@[expose] public section


namespace Chapter11

abbrev ConstantOn (f: ℝ → ℝ) (X: Set ℝ) : Prop := Constant (fun x : X ↦ f ↑x)

end Chapter11
