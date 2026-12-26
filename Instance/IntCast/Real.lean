module

public import Mathlib
public import Theorem.Analysis.Section_5_2.Part2
public import Mathlib.Algebra.Group.MinimalAxioms
public import Theorem.Analysis.Section_5_3.Part8
public import Theorem.Analysis.Section_5_3.Part7
@[expose] public section

namespace Chapter5

instance Real.instIntCast : IntCast Real where
  intCast n := ((n:ℚ):Real)

end Chapter5
