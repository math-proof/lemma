module
import all Def.CPythonListsort.Code.Correctness.ReverseModeAlgebra
import all Def.CPythonListsort.Code.Assembly.Order
public import Def.CPythonListsort.Code.Correctness.OriginRelabelEquivariance.Part6
public import Def.CPythonListsort.Code.Correctness.ReverseModeAlgebra


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Correctness/ReverseModeAlgebra.lean -/
/-!
# Order and stability algebra for reverse mode

These lemmas contain no evaluator reasoning.  They formalize the mathematical
effect of CPython's reverse-before / stable-forward-sort / reverse-after
pattern once evaluator equivariance has supplied the mirrored pre-finish
result.
-/
namespace CPythonListsort

universe u

/-- Either public direction selected by the Boolean mode is again a strict
weak order. -/
theorem BoolStrictWeakOrder.requestedComparator
    {lt : BoolComparator α} (h : BoolStrictWeakOrder lt) (reverse : Bool) :
    BoolStrictWeakOrder (requestedComparator lt reverse) := by
  cases reverse
  · exact h
  · exact { toIsStrictWeakOrder := {
      toIsStrictOrder := {
        toIrrefl := ⟨fun x => h.irrefl x⟩
        toIsTrans := ⟨fun x y z hxy hyz => h.trans z y x hyz hxy⟩ }
      incomp_trans := fun x y z hxy hyz => h.incomp_trans z y x hyz hxy } }

/-- Comparator equivalence is unchanged when the comparator arguments are
swapped. -/
theorem comparatorEquivalent_swapped (lt : BoolComparator α) (left right : α) :
    ComparatorEquivalent (swappedComparator lt) left right ↔
      ComparatorEquivalent lt left right := by
  simp [ComparatorEquivalent, swappedComparator, and_comm]

end CPythonListsort
