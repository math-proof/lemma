module
import all Def.CPythonListsort.Code.Transcription.ListSortImpl
import all Def.CPythonListsort.Code.Policy.PendingLayout
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part9
public import Theorem.List.Atlas.CPythonListsort.Code.Policy.StackDepth


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Policy/PushRunPreservation.lean -/
/-!
# Policy preservation across the pending-run push

The caller of `found_new_run` performs an unconditional `Array.push`.  Given
the policy facts established just before that call site, this file proves that
the enlarged stack tiles the enlarged scanned prefix and again has a
`PoweredPrefix`: all old entries form the initialized prefix and the new top's
stored power remains deliberately unconstrained.

The operation itself is total on every modeled state.  `ReadyToPush` appears
only on the preservation and capacity theorem; it is not consulted by either
the ordinary or traced implementation.
-/
namespace CPythonListsort

universe u v

private theorem appendSingleton
  {cursor limit : Nat}
  {runs : List PendingRun}
  {newRun : PendingRun}
-- given
  (hcover : PendingRunsCover cursor limit runs)
  (hbase : newRun.base = limit)
  (hnonnegative : newRun.len.Nonnegative)
  (hpositive : 0 < newRun.len.toNat) :
-- imply
  PendingRunsCover cursor (limit + newRun.len.toNat) (runs ++ [newRun]) := by
-- proof
  induction runs generalizing cursor with
  | nil =>
    simp only [PendingRunsCover] at hcover
    subst cursor
    simp [PendingRunsCover, PendingRun.endIndex, hbase, hnonnegative,
      hpositive]
  | cons run runs ih =>
    simp only [List.cons_append, PendingRunsCover] at hcover ⊢
    rcases hcover with
      ⟨hrunBase, hrunNonnegative, hrunPositive, hrunEnd, hrest⟩
    refine
      ⟨hrunBase, hrunNonnegative, hrunPositive, ?_,
        ih hrest⟩
    omega

/-- The unconditional source push extends the valid pending tiling by exactly
the newly discovered adjacent run. -/
theorem pushPendingRun_preserves_pendingLayout
    (state : MergeState κ ν) (scanned : Nat) (newRun : PendingRun)
    (hready : ReadyToPush state scanned newRun) :
    PendingLayout (pushPendingRun state newRun)
      (scanned + newRun.len.toNat) := by
  obtain ⟨hlayout, _, _, hadj, hnewNonnegative, hnewPositive, hwithin, _⟩ := hready
  rcases hlayout with
    ⟨hlistNonnegative, hdataBound, hscanned, hcover⟩
  have hcover' := appendSingleton hcover hadj
    hnewNonnegative hnewPositive
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [pushPendingRun] using hlistNonnegative
  · simpa [pushPendingRun] using hdataBound
  · simpa [pushPendingRun] using hwithin
  · simpa [pushPendingRun, Nat.add_assoc] using hcover'

end CPythonListsort
