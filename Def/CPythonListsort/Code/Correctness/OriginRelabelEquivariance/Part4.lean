module
public import Def.CPythonListsort.Code.Correctness.ScanStepCorrectness.Part3
public import Def.CPythonListsort.Code.Correctness.MergeForceCollapseCorrectness.Part2
public import Theorem.CPythonListsort.Code.Correctness.OriginRelabelEquivariance.Part3


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Correctness/OriginRelabelEquivariance.lean -/
/-!
# Equivariance under mirrored occurrence origins

Reverse-mode correctness compares the actual initially reversed execution,
whose carried origins run backwards, with a canonical execution over the
reversed source.  This file supplies the explicit relabeling and proves that
the implementation observes only occurrence values: changing every origin by
the same mirror map commutes with the data-moving evaluator.
-/
namespace CPythonListsort

universe u v

variable {alpha : Type u} {nu : Type v}

/-! ## Stable binary insertion -/

def mirrorBinarysortResult (size : Nat)
    (result : BinarysortResult (Occurrence alpha) nu) :
    BinarysortResult (Occurrence alpha) nu :=
  { result with slice := mirrorSortSlice size result.slice }

end CPythonListsort
