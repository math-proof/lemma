/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/MergeHi.lean -/

module

public import Def.CPythonListsort.Code.Transcription.Gallop.Part2
public import Structure.CPythonListsort.Code.Transcription.MergeState.Part3
public import Def.CPythonListsort.Code.Transcription.MergeMemory.Part3
public import Structure.CPythonListsort.Code.Transcription.MergeHi.Part2
public import Inductive.CPythonListsort.MergeHiPhase.straightNatNat.gallopingNatNat
/-!
# Right-to-left stable merge transcription

This module transcribes CPython's `merge_hi` from the pinned
`Objects/listobject.c`.  The active list remains in `MergeState.data`; the
shorter right run is copied into `MergeState.a`, whose optional cells retain
the distinction between allocated and initialized temporary storage.

The ordinary and galloping loops are represented by a fuel-bounded phase
machine.  Modeled assertion or bounds failures return `none`.  Exhaustion of
the explicit loop or of a nested gallop is instead observable through
`fuelExhausted`, while rejection by `merge_getmem` retains C's `-1` result.

Equality selects B while filling backward, leaving the equal A entry before it
in final forward order.  Galloping retains C's `na == 0` and `nb == 0` branches
for inconsistent but total comparators, including the `na - k` and `nb - k`
conversions from insertion indices to backward block lengths.

Version one has no comparator-error result.  CPython's comparator-error jumps
to `Fail` are deliberately absent, while the temp-to-data copyback shared by
C's `Succeed` and `Fail` labels remains on successful exits.  Distinct
temp/data block copies model `sortslice_memcpy`; blocks moved within `data` use
overlap-safe `SortSlice.memmove?`.
-/
public section




namespace CPythonListsort

universe u v w x

variable {κ : Type u} {ν : Type v}

structure MergeHiCursor (κ : Type u) (ν : Type v) where
  state : MergeState κ ν
  dest : Int
  ssa : Int
  ssb : Int
  basea : Int
  na : Nat
  nb : Nat
  minGallop : PySSize
  phase : MergeHiPhase

end CPythonListsort
