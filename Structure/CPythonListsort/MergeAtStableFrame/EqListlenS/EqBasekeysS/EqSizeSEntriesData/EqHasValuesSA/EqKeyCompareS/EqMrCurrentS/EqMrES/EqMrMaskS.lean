/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/MergeAtSafety.lean -/

module
public import Structure.CPythonListsort.Code.Transcription.MergeState.Part3
@[expose] public section


namespace CPythonListsort

universe u v
variable {κ : Type u} {ν : Type v}
/-- State fields which `merge_at` is forbidden to mutate.  The pending stack,
main data contents, temporary allocation, and adaptive `min_gallop` output are
intentionally absent because the operation may change them. -/
structure MergeAtStableFrame (before after : MergeState κ ν) : Prop where
  listlen : after.listlen = before.listlen
  basekeys : after.basekeys = before.basekeys
  dataSize : after.data.entries.size = before.data.entries.size
  tempValuesMode : after.a.hasValues = before.a.hasValues
  comparator : after.key_compare = before.key_compare
  mrCurrent : after.mr_current = before.mr_current
  mrE : after.mr_e = before.mr_e
  mrMask : after.mr_mask = before.mr_mask

end CPythonListsort
