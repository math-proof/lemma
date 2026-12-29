/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/CountRunSafety.lean -/
module
public import Theorem.CPythonListsort.Code.Assembly.AccessTrace.Part2
public import Lemma.List.Atlas.CPythonListsort.Code.Assembly.AccessTrace

public import Def.CPythonListsort.Code.Assembly.ReverseSliceSafety.Part2
public import Def.CPythonListsort.Code.Transcription.CountRun.Part4
public import Structure.CPythonListsort.Code.Assembly.CountRunSafety

/-!
# `count_run` safety

The evaluator below mirrors the reviewed `count_run` transcription while
producing its trace compositionally.  The Lean instrumentation reads the
previous entry and then the next entry; its comparator orientation and control
branch match CPython's `IF_NEXT_SMALLER`, without making a claim about C operand
evaluation order.  Every operational-equivalence-block, prefix, and whole-run
reversal delegates to the traced `sortslice_reverse` evaluator proved safe in
`ReverseSliceSafety`.

As in the v1 transcription, `BoolComparator` is total.  CPython's comparator
error/failure return path is therefore outside this model; the safety theorem is
for every total Boolean comparator, including inconsistent ones.
-/

public section


namespace CPythonListsort
open AccessTrace

universe u v

variable {κ : Type u} {ν : Type v}

namespace CountTraceSafe

theorem bind (current : TraceResult α) (next : α → TraceResult β)
    (value : α) (hresult : current.result = some value)
    (hcurrent : CountTraceSafe current)
    (hnext : CountTraceSafe (next value)) :
    CountTraceSafe (current.bind next) := by
  constructor
  · simp [TraceResult.trace_bind, hresult, AccessTrace.compose, hcurrent.fuel, hnext.fuel]
  · simp [TraceResult.trace_bind, hresult, AccessTrace.compose,
      hcurrent.noPushes, hnext.noPushes]
  · rw [TraceResult.trace_bind, hresult,
      AccessTrace.allAccessesInBounds_compose]
    exact ⟨hcurrent.bounds, hnext.bounds⟩
  · rw [TraceResult.trace_bind, hresult,
      AccessTrace.tempPayloadAccessesLive_compose]
    exact ⟨hcurrent.tempLive, hnext.tempLive⟩

theorem map (current : TraceResult α) (transform : α → β)
    (hcurrent : CountTraceSafe current) :
    CountTraceSafe (current.map transform) := by
  constructor
  · simpa [TraceResult.map] using hcurrent.fuel
  · simpa [TraceResult.map] using hcurrent.noPushes
  · simpa [TraceResult.map] using hcurrent.bounds
  · simpa [TraceResult.map] using hcurrent.tempLive

end CountTraceSafe
end CPythonListsort
