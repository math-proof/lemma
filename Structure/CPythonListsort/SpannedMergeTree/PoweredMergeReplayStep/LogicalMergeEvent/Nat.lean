/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/MergeTreeCost.lean -/

module
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part9
public import Def.CPythonListsort.Code.Assembly.MergeCost.Part3
public import Def.CPythonListsort.Code.Assembly.MergeTreeCost.Part3
@[expose] public section


namespace CPythonListsort.SpannedMergeTree

/-- A logical merge observation paired with the node-power label used in the
paper-facing tree.  The implementation trace supplies the raw event; the
PowerSort bridge supplies and verifies the label. -/
structure PoweredMergeReplayStep where
  event : LogicalMergeEvent
  power : Nat
  deriving DecidableEq, Repr

end CPythonListsort.SpannedMergeTree
