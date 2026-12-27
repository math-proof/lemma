module
public import Mathlib
public import Def.CPythonListsort.Code.Assembly.MergeForceCollapseSafety
public import Def.CPythonListsort.Code.Transcription.MergeForceCollapse
public import Lemma.List.Atlas.CPythonListsort.Code.Assembly.AccessTrace
public import Lemma.List.Atlas.CPythonListsort.Code.Assembly.TopLevelErasure
open CPythonListsort.AccessTrace CPythonListsort.MergeAtStableFrame
public section


namespace CPythonListsort

private theorem erase_forceCollapseIndexTraced
  {κ : Type u}
  {ν : Type v}
  {state : MergeState κ ν} :
-- imply
  (forceCollapseIndexTraced? state).erase = forceCollapseIndex? state := by
-- proof
  unfold forceCollapseIndexTraced? forceCollapseIndex?
  by_cases hmany : 1 < state.pending.size
  · simp only [hmany, if_true]
    let i := state.pending.size - 2
    by_cases hpositive : 0 < i
    · have hlower : i - 1 < state.pending.size := by omega
      have hupper : i + 1 < state.pending.size := by
        dsimp [i]
        omega
      let previous := state.pending[i - 1]
      let following := state.pending[i + 1]
      have hprevious : state.pending[i - 1]? = some previous :=
        Array.getElem?_eq_getElem hlower
      have hfollowing : state.pending[i + 1]? = some following :=
        Array.getElem?_eq_getElem hupper
      have hpositive' : 0 < state.pending.size - 2 := by
        simpa [i] using hpositive
      rw [if_pos hpositive']
      simp only [TraceResult.erase_bind, TraceResult.erase_pendingRunRead]
      have hlowerNonnegative : 0 ≤ Int.ofNat (i - 1) := Int.natCast_nonneg _
      rw [if_pos hlowerNonnegative]
      have hlowerToNat : (Int.ofNat (i - 1)).toNat = i - 1 := rfl
      rw [hlowerToNat, hprevious]
      rw [if_pos hpositive']
      simp only [Option.bind_some, TraceResult.erase_map,
        TraceResult.erase_pendingRunRead]
      have hupperNonnegative :
        0 ≤ Int.ofNat (state.pending.size - 2 + 1) := Int.natCast_nonneg _
      rw [if_pos hupperNonnegative]
      have hupperToNat :
        (Int.ofNat (state.pending.size - 2 + 1)).toNat =
          state.pending.size - 2 + 1 := rfl
      rw [hupperToNat]
      have hfollowing' :
        state.pending[state.pending.size - 2 + 1]? = some following := by
        simpa [i] using hfollowing
      rw [hfollowing']
      simp only [Option.map_some]
      by_cases hcomparison : previous.len.slt following.len <;>
        simp [hcomparison]
    · have hnotThree : ¬2 < state.pending.size := by
        dsimp [i] at hpositive
        omega
      simp [hnotThree]
      rfl
  · simp [hmany, TraceResult.erase_failure]


/--
[erase_mergeForceCollapseLoopTraced_of_mergeAt](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/TopLevelErasureForceCollapse.lean)
-/
theorem erase_mergeForceCollapseLoopTraced_of_mergeAt
  {κ : Type u}
  {ν : Type v}
  {fuel : Nat}
  {state : MergeState κ ν}
-- given
  (hMergeAt : ∀ (state : MergeState κ ν) (i : Nat), (mergeAtTraced? state i).erase = mergeAt? state i) :
-- imply
  (mergeForceCollapseLoopTraced? fuel state).erase = mergeForceCollapseLoop? fuel state := by
-- proof
  induction fuel generalizing state with
  | zero =>
    simp only [mergeForceCollapseLoopTraced?, mergeForceCollapseLoop?]
    by_cases hdone : state.pending.size ≤ 1
    · rw [if_pos hdone, if_pos hdone]
      rfl
    · rw [if_neg hdone, if_neg hdone]
      simp [TraceResult.erase_markFuelExhausted]
      rfl
  | succ fuel ih =>
    simp only [mergeForceCollapseLoopTraced?, mergeForceCollapseLoop?]
    by_cases hmany : 1 < state.pending.size
    · rw [if_pos hmany, if_pos hmany, TraceResult.erase_bind,
      erase_forceCollapseIndexTraced]
      cases hindex : forceCollapseIndex? state with
      | none => simp [TraceResult.erase_failure]
      | some i =>
        simp only [Option.bind_some, TraceResult.erase_bind,
          hMergeAt]
        cases hmerged : mergeAt? state i with
        | none => simp [TraceResult.erase_failure]
        | some merged =>
          simp only [Option.bind_some]
          by_cases hContinue :
            merged.returnCode = 0 ∧ !merged.fuelExhausted
          · rw [if_pos hContinue, if_pos hContinue]
            exact ih (state := merged.state)
          · rw [if_neg hContinue, if_neg hContinue]
            rfl
    · rw [if_neg hmany, if_neg hmany]
      rfl

end CPythonListsort

namespace CPythonListsort

/--
[erase_mergeForceCollapseTraced](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/TopLevelErasureForceCollapse.lean)
-/
theorem erase_mergeForceCollapseTraced
  {κ : Type u}
  {ν : Type v}
  {state : MergeState κ ν} :
-- imply
  (mergeForceCollapseTraced? state).erase = mergeForceCollapse? state := by
-- proof
  exact erase_mergeForceCollapseLoopTraced_of_mergeAt (fun _ _ => erase_mergeAtTraced)

end CPythonListsort


-- created on 2026-10-23
