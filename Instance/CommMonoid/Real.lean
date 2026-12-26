module

public import Mathlib
public import Theorem.Analysis.Section_5_2.Part2
public import Mathlib.Algebra.Group.MinimalAxioms
public import Theorem.Analysis.Section_5_3.Part8
public import Theorem.Analysis.Section_5_3.Part7
@[expose] public section

namespace Chapter5

/-- Proposition 5.3.11 (laws of algebra) -/
noncomputable instance Real.instCommMonoid : CommMonoid Real where
  mul_assoc := Real.mul_assoc
  one_mul := fun a => Real.one_mul a
  mul_one := fun a => Real.mul_one a
  mul_comm := Real.mul_comm

end Chapter5
