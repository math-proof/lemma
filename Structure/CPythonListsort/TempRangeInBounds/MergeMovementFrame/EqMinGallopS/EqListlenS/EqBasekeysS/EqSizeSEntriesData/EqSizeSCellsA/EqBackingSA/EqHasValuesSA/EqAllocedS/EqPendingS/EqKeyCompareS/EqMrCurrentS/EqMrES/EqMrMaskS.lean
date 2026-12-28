/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/MergeTracePrimitives.lean -/

module
public import Structure.CPythonListsort.Code.Transcription.MergeState.Part3
@[expose] public section


namespace CPythonListsort.TempRangeInBounds

universe u v
open SortSlice
/-- Fields and extents unchanged by every movement primitive in this module.
The main contents and temporary contents are intentionally absent. -/
structure MergeMovementFrame (before after : MergeState κ ν) : Prop where
  minGallop : after.min_gallop = before.min_gallop
  listlen : after.listlen = before.listlen
  basekeys : after.basekeys = before.basekeys
  dataSize : after.data.entries.size = before.data.entries.size
  tempSize : after.a.cells.size = before.a.cells.size
  tempBacking : after.a.backing = before.a.backing
  tempValuesMode : after.a.hasValues = before.a.hasValues
  alloced : after.alloced = before.alloced
  pending : after.pending = before.pending
  comparator : after.key_compare = before.key_compare
  mrCurrent : after.mr_current = before.mr_current
  mrE : after.mr_e = before.mr_e
  mrMask : after.mr_mask = before.mr_mask

end CPythonListsort.TempRangeInBounds
