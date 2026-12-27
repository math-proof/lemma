/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/BinarysortSafety.lean -/

module

public import Structure.CPythonListsort.Code.Assembly.SortSliceSafety
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part6
public import Def.CPythonListsort.Code.Transcription.Binarysort.Part3
public import Mathlib
public import Def.CPythonListsort.Code.Assembly.BinarysortSafety
/-!
# `binarysort` safety

This module instruments CPython's stable binary insertion sort directly from
the traced `SortSlice` primitives.  The trace follows the source phases: read
the key pivot, probe binary-search midpoints, shift keys from right to left,
write the key pivot, and then (when values storage is present) read, shift, and
write the synchronized payloads.  Explicit fuel exhaustion remains observable
but is proved unreachable on source-admitted calls.

Version-one delta: the pinned C `IFLT` can jump to `fail` when comparison
raises, while this snapshot model's `BoolComparator` is pure and total.  The
traced evaluator therefore has no comparator-failure result or comparator
event; exact erasure below is to the reviewed Lean transcription on that
explicitly narrower comparator model.
-/
public section




namespace CPythonListsort

universe u v

variable {κ : Type u} {ν : Type v}

/-! ## Compositional trace safety -/

/-- The four trace obligations carried through binarysort's nested loops. -/
structure BinarysortTraceSafe (execution : AccessTrace.TraceResult α) : Prop where
  fuel : execution.trace.fuelExhausted = false
  noPushes : execution.trace.pushDepths = []
  bounds : execution.trace.allAccessesInBounds
  tempLive : execution.trace.tempPayloadAccessesLive

namespace BinarysortTraceSafe

structure BinarysortTraceMetadata (execution : AccessTrace.TraceResult α) : Prop where
  fuel : execution.trace.fuelExhausted = false
  noPushes : execution.trace.pushDepths = []
  tempLive : execution.trace.tempPayloadAccessesLive

end BinarysortTraceSafe
end CPythonListsort
