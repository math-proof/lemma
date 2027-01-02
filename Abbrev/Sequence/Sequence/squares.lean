module
public import Def.Analysis.Section_5_1
@[expose] public section


namespace Chapter5

/-- Example 5.1.2 (a) -/
abbrev Sequence.squares : Sequence := Sequence.ofNatFun (fun n:ℕ ↦ (n^2:ℚ))

end Chapter5
