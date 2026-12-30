module
public import Mathlib
public import Mathlib.Algebra.Group.MinimalAxioms
public import Theorem.Analysis.Section_4_1.Part5
set_option doc.verso.suggestions false


public section

namespace Section_4_1

instance Int.instNatCast : NatCast Int where
  natCast n := n —— 0

end Section_4_1
