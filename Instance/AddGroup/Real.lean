module

public import Mathlib
public import Theorem.Analysis.Section_5_2.Part2
public import Mathlib.Algebra.Group.MinimalAxioms
public import Theorem.Analysis.Section_5_3.Part8
public import Theorem.Analysis.Section_5_3.Part7
public import Instance.Neg.Real
@[expose] public section

namespace Chapter5

/-- Proposition 5.3.11 (laws of algebra) -/
noncomputable instance Real.addGroup_inst : AddGroup Real :=
  AddGroup.ofLeftAxioms Real.add_assoc (fun a => Real.zero_add a) (fun a => Real.neg_add_cancel a)

end Chapter5
