module
public import Mathlib
public import Mathlib.Algebra.Group.MinimalAxioms
public import Theorem.Analysis.Section_4_1.Part7
public import Instance.LE.Int
set_option doc.verso.suggestions false


public section
namespace Section_4_1

/-- Definition 4.1.10 (Ordering of the integers, strict) -/
instance Int.instLT : LT Int where
  lt n m := n ≤ m ∧ n ≠ m

end Section_4_1
