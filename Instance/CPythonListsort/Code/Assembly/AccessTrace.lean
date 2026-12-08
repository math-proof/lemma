/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/AccessTrace.lean -/

module

public import Def.CPythonListsort.Code.Assembly.AccessTrace
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part2
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part5
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part6
/-!
# Compositional access and pending-push traces

This module provides the trace carrier used by the comparator-independent
safety layer.  An access event describes an *attempt*: instrumentation emits
the event before consulting the modeled array, so an invalid access is retained
in the trace even when the local evaluator returns `none`.  Temporary payload
events carry the backing state observed at that same point.  Reads of
`TempStorage.hasValues` and `MergeState.alloced` are metadata reads, not payload
events, and therefore do not use the temporary-payload region.

Local instrumented evaluators return `TraceResult`s.  `TraceResult.bind`
concatenates their local traces in execution order and preserves the trace of a
failed operation.  The later top-level instrumented evaluator must be assembled
from those local evaluators; wrapping the existing evaluator in an empty trace
would not satisfy this interface's intended use.

Pending pushes are deliberately separate from ordinary indexed accesses.  The
wrapper below performs the existing unconditional `Array.push` first and then
records its resulting depth.  There is no capacity guard, refusal result,
clamping operation, or assertion-failure event in this trace model.
-/

@[expose] public section

namespace CPythonListsort

universe u v w

namespace AccessEvent

instance (event : AccessEvent) : Decidable event.InBounds :=
  inferInstanceAs (Decidable (0 ≤ event.index ∧ event.index < Int.ofNat event.extent))

instance (event : AccessEvent) : Decidable (TempPayloadLive event) := by
  unfold TempPayloadLive
  cases event.region <;> infer_instance

end AccessEvent

namespace AccessTrace

instance (trace : AccessTrace) : Decidable (allAccessesInBounds trace) := by
  unfold allAccessesInBounds
  infer_instance

instance (trace : AccessTrace) : Decidable (tempPayloadAccessesLive trace) := by
  unfold tempPayloadAccessesLive
  infer_instance

end AccessTrace
end CPythonListsort
