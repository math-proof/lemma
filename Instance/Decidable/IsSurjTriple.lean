module
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Theorem.v1.Atlas.NumberTheoryI.code.GroupCounts.Part4
public import Def.v1.Atlas.NumberTheoryI.code.GroupCounts.Part5
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
open scoped Classical


@[expose] public section

namespace GroupCounts

section Z4Z3

instance (a b c : ZMod 4) : Decidable (isSurjTriple a b c) := by
  unfold isSurjTriple; infer_instance

end Z4Z3
end GroupCounts
