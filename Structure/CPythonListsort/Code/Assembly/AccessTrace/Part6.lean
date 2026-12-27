/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/AccessTrace.lean -/

module

public import Def.CPythonListsort.Code.Transcription.MergeMemory.Part3
public import Structure.CPythonListsort.Code.Assembly.AccessTrace.Part5
public import Inductive.CPythonListsort.PolicyEvent.formedPendingPushEvent.mergeLogicalMergeEvent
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
public section




namespace CPythonListsort

universe u v w

/-- Ordered observations made by an instrumented evaluator.

`accesses`, `pushDepths`, `memoryEvents`, and `policyEvents` are chronological
within their respective channels.  A `pushDepths` entry is the pending-array
size *after* one unconditional push.  Fuel exhaustion composes by Boolean
disjunction. -/
structure AccessTrace where
  accesses : List AccessEvent
  pushDepths : List Nat
  memoryEvents : List MergeMemoryEvent := []
  policyEvents : List PolicyEvent := []
  fuelExhausted : Bool
  deriving DecidableEq, Repr

end CPythonListsort
