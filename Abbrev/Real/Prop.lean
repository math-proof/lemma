module
public import Abbrev.Analysis.Section_5_4
@[expose] public section


namespace Chapter5

abbrev Real.IsPos (x:Real) : Prop :=
  ∃ a:ℕ → ℚ, BoundedAwayPos a ∧ (Sequence.ofNatFun a).IsCauchy ∧ x = LIM a

abbrev Real.IsNeg (x:Real) : Prop :=
  ∃ a:ℕ → ℚ, BoundedAwayNeg a ∧ (Sequence.ofNatFun a).IsCauchy ∧ x = LIM a

end Chapter5
