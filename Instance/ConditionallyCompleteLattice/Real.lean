module
public import Mathlib
public import Theorem.Analysis.Section_5_4.Part4
public import Theorem.Analysis.Section_5_5.Part4
public import Instance.SupSet.Real
@[expose] public section

namespace Chapter5

/-- Use the {name}`sSup` operation to build a conditionally complete lattice structure on {name}`Real`. -/
noncomputable instance Real.inst_conditionallyCompleteLattice :
    ConditionallyCompleteLattice Real :=
  conditionallyCompleteLatticeOfLatticeOfsSup Real
  (by intros; solve_by_elim [ExtendedReal.sup_of_bounded])

end Chapter5
