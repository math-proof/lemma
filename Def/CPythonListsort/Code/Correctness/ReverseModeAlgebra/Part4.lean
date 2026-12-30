module
public import Def.CPythonListsort.Code.Correctness.OriginRelabelEquivariance.Part6
public import Theorem.CPythonListsort.Code.Correctness.ReverseModeAlgebra.Part3


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Correctness/ReverseModeAlgebra.lean -/
/-!
# Order and stability algebra for reverse mode

These lemmas contain no evaluator reasoning.  They formalize the mathematical
effect of CPython's reverse-before / stable-forward-sort / reverse-after
pattern once evaluator equivariance has supplied the mirrored pre-finish
result.
-/
namespace CPythonListsort.ListSortInput

/-- A validated top-level input with its complete paired-entry array reversed. -/
def reverseEntries (input : ListSortInput κ ν) : ListSortInput κ ν where
  slice := input.slice.reverseEntries
  hasKeyfunc := input.hasKeyfunc
  valuesMode := input.valuesMode.reverseEntries

end CPythonListsort.ListSortInput
