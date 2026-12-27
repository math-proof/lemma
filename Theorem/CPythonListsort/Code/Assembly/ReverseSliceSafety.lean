/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/ReverseSliceSafety.lean -/
module

public import Structure.CPythonListsort.Code.Assembly.SortSliceSafety
public import Def.CPythonListsort.Code.Transcription.ReverseSlice
public import Structure.CPythonListsort.Code.Assembly.ReverseSliceSafety
public import Theorem.CPythonListsort.Code.Assembly.AccessTrace.Part2
public import Lemma.List.Atlas.CPythonListsort.Code.Assembly.AccessTrace

/-!
# Slice-reversal safety

This module instruments the two physical phases of CPython's
`sortslice_reverse`.  A key phase is always executed; a synchronized-values
phase is executed from the same pre-state exactly when the explicit values
mode is enabled.  Each phase performs the reviewed reversal itself through
typed access wrappers, so the trace is produced by execution rather than
attached to an independently computed result.
-/

public section


namespace CPythonListsort

universe u v

variable {κ : Type u} {ν : Type v}

namespace ReverseSlicePhase

namespace ReverseTraceSafe
open AccessTrace

theorem pure (value : α) : ReverseTraceSafe (TraceResult.pure value) := by
  exact ⟨rfl, rfl, AccessTrace.allAccessesInBounds_empty, AccessTrace.tempPayloadAccessesLive_empty⟩

theorem bind (current : TraceResult α) (next : α → TraceResult β)
    (value : α) (hresult : current.result = some value)
    (hcurrent : ReverseTraceSafe current)
    (hnext : ReverseTraceSafe (next value)) :
    ReverseTraceSafe (current.bind next) := by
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

end ReverseTraceSafe
end ReverseSlicePhase
end CPythonListsort
