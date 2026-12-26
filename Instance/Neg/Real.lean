module

public import Mathlib
public import Theorem.Analysis.Section_5_2.Part2
public import Mathlib.Algebra.Group.MinimalAxioms
public import Theorem.Analysis.Section_5_3.Part8
public import Theorem.Analysis.Section_5_3.Part7
@[expose] public section

namespace Chapter5

noncomputable instance Real.instNeg : Neg Real where
  neg x := ((-1:ℚ):Real) * x

end Chapter5
