module
public import Mathlib
public import Mathlib.Algebra.Group.MinimalAxioms
public import Theorem.Analysis.Section_4_1.Part7
set_option doc.verso.suggestions false


public section
namespace Section_4_1

/-- Definition 4.1.10 (Ordering of the integers, non-strict) -/
instance Int.instLE : LE Int where
  le n m := ∃ a:ℕ, m = n + a

end Section_4_1
