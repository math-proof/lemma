module
public import Def.CPythonListsort.Code.Correctness.OriginRelabelEquivariance.Part6
public import Def.CPythonListsort.Code.Correctness.ReverseModeAlgebra.Part3


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Correctness/ReverseModeAlgebra.lean -/
/-!
# Order and stability algebra for reverse mode

These lemmas contain no evaluator reasoning.  They formalize the mathematical
effect of CPython's reverse-before / stable-forward-sort / reverse-after
pattern once evaluator equivariance has supplied the mirrored pre-finish
result.
-/
namespace CPythonListsort.SortSlice

universe u

/-- Reversal cannot change keyed/unkeyed payload representation mode. -/
theorem ValuesModeInvariant.reverseEntries
    {hasKeyfunc : Bool} {slice : SortSlice κ ν}
    (h : ValuesModeInvariant hasKeyfunc slice) :
    ValuesModeInvariant hasKeyfunc slice.reverseEntries := by
  unfold SortSlice.reverseEntries
  intro index hindex
  have hindex' : index < slice.entries.size := by
    simpa using hindex
  have hsource : slice.entries.size - 1 - index < slice.entries.size := by
    omega
  simpa using
    h (slice.entries.size - 1 - index) hsource

end CPythonListsort.SortSlice
