/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/BinarysortSafety.lean -/
module
import Lemma.List.Atlas.CPythonListsort.Code.Assembly.SortSliceSafety

public import Structure.CPythonListsort.Code.Assembly.SortSliceSafety
public import Def.CPythonListsort.Code.Transcription.Binarysort.Part3
public import Mathlib
public import Structure.CPythonListsort.Code.Assembly.BinarysortSafety.Part2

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
open AccessTrace

universe u v

variable {κ : Type u} {ν : Type v}

namespace BinarysortTraceSafe

private theorem bind_result_of_eq_some (current : TraceResult α)
    (next : α → TraceResult β) (value : α)
    (hresult : current.result = some value) :
    (current.bind next).result = (next value).result := by
  change (current.bind next).erase = (next value).erase
  rw [TraceResult.erase_bind]
  change current.result.bind (fun item => (next item).result) = _
  rw [hresult]
  rfl

private theorem pure (value : α) : BinarysortTraceSafe (TraceResult.pure value) := by
  exact
    { fuel := rfl
      noPushes := rfl
      bounds := AccessTrace.allAccessesInBounds_empty
      tempLive := AccessTrace.tempPayloadAccessesLive_empty }

private theorem bind (current : TraceResult α) (next : α → TraceResult β)
    (value : α) (hresult : current.result = some value)
    (hcurrent : BinarysortTraceSafe current)
    (hnext : BinarysortTraceSafe (next value)) :
    BinarysortTraceSafe (current.bind next) := by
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

private theorem keysRead_safe (slice : SortSlice κ ν) (index : Int)
    (hindex : SortSlice.IndexInBounds slice index) :
    BinarysortTraceSafe (TraceResult.sortSliceKeysRead? slice index) := by
  constructor
  · simp [TraceResult.trace_sortSliceKeysRead, AccessTrace.singletonAccess]
  · simp [TraceResult.trace_sortSliceKeysRead, AccessTrace.singletonAccess]
  · rw [TraceResult.trace_sortSliceKeysRead]
    simpa [AccessTrace.allAccessesInBounds, AccessTrace.singletonAccess,
      AccessEvent.InBounds, SortSlice.IndexInBounds] using hindex
  · simp [TraceResult.trace_sortSliceKeysRead,
      AccessTrace.tempPayloadAccessesLive, AccessTrace.singletonAccess,
      AccessEvent.TempPayloadLive]

private theorem indexInBounds_of_range_offset
    (slice : SortSlice κ ν) (base : Int) (n offset : Nat)
    (hrange : SortSlice.RangeInBounds slice base n)
    (hoffset : offset < n) :
    SortSlice.IndexInBounds slice (base + Int.ofNat offset) := by
  rcases hrange with ⟨hbase, hend⟩
  constructor
  · exact add_nonneg hbase (Int.natCast_nonneg _)
  · have hoffsetInt : Int.ofNat offset < Int.ofNat n :=
      (Int.ofNat_lt).2 hoffset
    omega

private theorem read_result_of_indexInBounds (slice : SortSlice κ ν)
    (index : Int) (hindex : SortSlice.IndexInBounds slice index) :
    ∃ entry,
      (TraceResult.sortSliceKeysRead? slice index).result = some entry ∧
        slice.read? index = some entry := by
  rcases SortSlice.read_eq_some_of_indexInBounds slice index hindex with
    ⟨entry, hread⟩
  refine ⟨entry, ?_, hread⟩
  change (TraceResult.sortSliceKeysRead? slice index).erase = some entry
  exact TraceResult.erase_sortSliceKeysRead.trans hread

/-- Interval width is a sufficient fuel measure: every active comparison
strictly shrinks the unknown interval, so `right - left` units suffice. -/
theorem binarysortSearchTraced_safe
    (fuel : Nat) (lt : BoolComparator κ) (slice : SortSlice κ ν)
    (base : Int) (pivot : SortSliceEntry κ ν) (left right n : Nat)
    (hrange : SortSlice.RangeInBounds slice base n)
    (hle : left ≤ right) (hright : right ≤ n)
    (hwidth : right - left ≤ fuel) :
    ∃ result,
      BinarysortSearchSafetyPost fuel lt slice base pivot left right result := by
  induction fuel generalizing left right with
  | zero =>
      have heq : left = right := by omega
      subst right
      let result : BinarySearchResult :=
        { position := left, fuelExhausted := false }
      refine ⟨result, ?_⟩
      exact
        { resultEq := by
            simp [binarysortSearchTraced?, TraceResult.pure, result]
          resultFuel := rfl
          traceSafe := by
            simpa [binarysortSearchTraced?, result] using
              (BinarysortTraceSafe.pure result)
          positionLower := Nat.le_refl _
          positionUpper := Nat.le_refl _ }
  | succ fuel ih =>
      by_cases hactive : left < right
      · let middle := (left + right) / 2
        have hmiddleLower : left ≤ middle := by
          dsimp [middle]
          omega
        have hmiddleUpper : middle < right := by
          dsimp [middle]
          omega
        have hmiddleN : middle < n := lt_of_lt_of_le hmiddleUpper hright
        have hindex :=
          indexInBounds_of_range_offset slice base n middle hrange hmiddleN
        rcases read_result_of_indexInBounds slice (base + Int.ofNat middle)
            hindex with ⟨entry, hreadResult, hread⟩
        have hreadSafe := keysRead_safe slice (base + Int.ofNat middle) hindex
        by_cases hlt : lt pivot.key entry.key = true
        · have hnextWidth : middle - left ≤ fuel := by
            dsimp [middle]
            omega
          rcases ih left middle hmiddleLower (Nat.le_trans
              hmiddleUpper.le hright) hnextWidth with ⟨result, hpost⟩
          have htrace : BinarysortTraceSafe
              ((TraceResult.sortSliceKeysRead? slice
                (base + Int.ofNat middle)).bind fun current =>
                  if iflt lt pivot.key current.key then
                    binarysortSearchTraced? fuel lt slice base pivot left middle
                  else
                    binarysortSearchTraced? fuel lt slice base pivot
                      (middle + 1) right) :=
            BinarysortTraceSafe.bind _ _ entry hreadResult hreadSafe
              (by simpa [iflt, hlt] using hpost.traceSafe)
          refine ⟨result, ?_⟩
          exact
            { resultEq := by
                unfold binarysortSearchTraced?
                rw [ite_eq_left hactive]
                dsimp only
                rw [BinarysortTraceSafe.bind_result_of_eq_some _ _ entry
                  hreadResult]
                simpa [middle, iflt, hlt] using hpost.resultEq
              resultFuel := hpost.resultFuel
              traceSafe := by
                simpa [binarysortSearchTraced?, hactive, middle, iflt, hlt]
                  using htrace
              positionLower := hpost.positionLower
              positionUpper := Nat.le_trans hpost.positionUpper hmiddleUpper.le }
        · have hnextWidth : right - (middle + 1) ≤ fuel := by
            dsimp [middle]
            omega
          rcases ih (middle + 1) right (Nat.succ_le_of_lt hmiddleUpper)
              hright hnextWidth with ⟨result, hpost⟩
          have htrace : BinarysortTraceSafe
              ((TraceResult.sortSliceKeysRead? slice
                (base + Int.ofNat middle)).bind fun current =>
                  if iflt lt pivot.key current.key then
                    binarysortSearchTraced? fuel lt slice base pivot left middle
                  else
                    binarysortSearchTraced? fuel lt slice base pivot
                      (middle + 1) right) :=
            BinarysortTraceSafe.bind _ _ entry hreadResult hreadSafe
              (by simpa [iflt, hlt] using hpost.traceSafe)
          refine ⟨result, ?_⟩
          exact
            { resultEq := by
                unfold binarysortSearchTraced?
                rw [ite_eq_left hactive]
                dsimp only
                rw [BinarysortTraceSafe.bind_result_of_eq_some _ _ entry
                  hreadResult]
                simpa [middle, iflt, hlt] using hpost.resultEq
              resultFuel := hpost.resultFuel
              traceSafe := by
                simpa [binarysortSearchTraced?, hactive, middle, iflt, hlt]
                  using htrace
              positionLower := Nat.le_trans hmiddleLower
                (Nat.le_trans (Nat.le_succ middle) hpost.positionLower)
              positionUpper := hpost.positionUpper }
      · have heq : left = right := Nat.le_antisymm hle (Nat.le_of_not_gt hactive)
        subst right
        let result : BinarySearchResult :=
          { position := left, fuelExhausted := false }
        refine ⟨result, ?_⟩
        exact
          { resultEq := by
              simp [binarysortSearchTraced?, TraceResult.pure, result]
            resultFuel := rfl
            traceSafe := by
              simpa [binarysortSearchTraced?, result] using
                (BinarysortTraceSafe.pure result)
            positionLower := Nat.le_refl _
            positionUpper := Nat.le_refl _ }

end BinarysortTraceSafe
end CPythonListsort
