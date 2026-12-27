/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/MergeLoSafety.lean -/

module
public import Structure.CPythonListsort.Code.Assembly.MergeLoSafety
@[expose] public section


namespace CPythonListsort.MergeLoStableFrame.MergeLoStorageFrame.MergeLoMachineInvariant

universe u v w
variable {κ : Type u} {ν : Type v}
/-- Postcondition threaded through the terminal helpers and the recursive
driver.  Its reference argument is the exact reviewed fragment represented by
the traced execution. -/
structure MergeLoCorePost
    (origin : MergeState κ ν) (tempTotal : Nat)
    (execution : AccessTrace.TraceResult (MergeLoResult κ ν))
    (reference : Option (MergeLoResult κ ν))
    (result : MergeLoResult κ ν) : Prop where
  resultEq : execution.result = some result
  returnCode : result.returnCode = 0
  resultFuel : result.fuelExhausted = false
  traceSafe : TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess.MovementTraceSafe execution
  exactErasure : execution.erase = reference
  tempCapacity : tempTotal ≤ result.state.a.cells.size
  tempInvariant : TempStorageInv result.state.a result.state.alloced
  tempLive : result.state.a.Live
  valuesMode :
    SortSlice.ValuesModeInvariant result.state.a.hasValues result.state.data
  stableFrame : MergeLoStableFrame origin result.state
  storageFrame : MergeLoStorageFrame origin result.state

end CPythonListsort.MergeLoStableFrame.MergeLoStorageFrame.MergeLoMachineInvariant
