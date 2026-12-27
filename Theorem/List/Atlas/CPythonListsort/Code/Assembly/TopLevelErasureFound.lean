module
public import Mathlib
public import Def.CPythonListsort.Code.Assembly.FoundNewRunSafety
public import Def.CPythonListsort.Code.Transcription.FoundNewRun
public import Lemma.List.Atlas.CPythonListsort.Code.Assembly.AccessTrace
public import Lemma.List.Atlas.CPythonListsort.Code.Assembly.TopLevelErasure
open CPythonListsort.AccessTrace CPythonListsort.MergeAtStableFrame
public section


namespace CPythonListsort

private theorem erase_setTopPowerTraced
  {κ : Type u}
  {ν : Type v}
  {state : MergeState κ ν}
  {power : Nat} :
-- imply
  (setTopPowerTraced? state power).erase = setTopPower? state power := by
-- proof
  unfold setTopPowerTraced? setTopPower?
  split
  · rfl
  · rw [TraceResult.erase_pendingRunPowerWrite]
    have hnonnegative :
      0 ≤ Int.ofNat (state.pending.size - 1) := Int.natCast_nonneg _
    rw [if_pos hnonnegative]
    have htoi :
      (Int.ofNat (state.pending.size - 1)).toNat =
        state.pending.size - 1 := rfl
    rw [htoi]
    generalize hlookup : state.pending[state.pending.size - 1]? = lookup
    cases lookup <;> simp [Option.map, hlookup]


/--
[erase_foundNewRunLoopTraced_of_mergeAt](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/TopLevelErasureFound.lean)
-/
theorem erase_foundNewRunLoopTraced_of_mergeAt
  {κ : Type u}
  {ν : Type v}
-- given
  (hMergeAt : ∀ (state : MergeState κ ν) (i : Nat), (mergeAtTraced? state i).erase = mergeAt? state i) :
-- imply
  ∀ (fuel : Nat) (state : MergeState κ ν) (power : Nat), (foundNewRunLoopTraced? fuel state power).erase = foundNewRunLoop? fuel state power := by
-- proof
  intro fuel
  induction fuel with
  | zero =>
    intro state power
    simp [foundNewRunLoopTraced?, foundNewRunLoop?,
      TraceResult.erase_markFuelExhausted, foundNewRunOutOfFuel]
    rfl
  | succ fuel ih =>
    intro state power
    simp only [foundNewRunLoopTraced?, foundNewRunLoop?]
    by_cases hmany : 1 < state.pending.size
    · rw [if_pos hmany, if_pos hmany, TraceResult.erase_bind,
      TraceResult.erase_pendingRunRead]
      have hnonnegative :
        0 ≤ Int.ofNat (state.pending.size - 2) := Int.natCast_nonneg _
      rw [if_pos hnonnegative]
      have htoi :
        (Int.ofNat (state.pending.size - 2)).toNat =
          state.pending.size - 2 := rfl
      rw [htoi]
      cases hpreceding : state.pending[state.pending.size - 2]? with
      | none => simp [TraceResult.erase_failure]
      | some preceding =>
        simp only [Option.bind_some]
        cases hpower : preceding.power with
        | none => simp [TraceResult.erase_failure]
        | some precedingPower =>
          simp only
          by_cases hcollapse : power < precedingPower
          · rw [if_pos hcollapse, if_pos hcollapse,
            TraceResult.erase_bind, hMergeAt]
            cases hmerged : mergeAt? state (state.pending.size - 2) with
            | none => simp [TraceResult.erase_failure]
            | some merged =>
              simp only [Option.bind_some]
              by_cases hsuccess :
                merged.returnCode = 0 ∧ !merged.fuelExhausted
              · rw [if_pos hsuccess, if_pos hsuccess]
                exact ih merged.state power
              · rw [if_neg hsuccess, if_neg hsuccess]
                rfl
          · rw [if_neg hcollapse, if_neg hcollapse,
            TraceResult.erase_map, erase_setTopPowerTraced]
            cases hset : setTopPower? state power with
            | none => simp [TraceResult.erase_failure]
            | some after =>
              simp only [Option.map_some]
              rfl
    · rw [if_neg hmany, if_neg hmany, TraceResult.erase_map,
      erase_setTopPowerTraced]
      cases hset : setTopPower? state power with
      | none => simp [TraceResult.erase_failure]
      | some after =>
        simp only [Option.map_some]
        rfl

end CPythonListsort

namespace CPythonListsort

/--
[erase_foundNewRunTraced](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/TopLevelErasureFound.lean)
-/
theorem erase_foundNewRunTraced
  {κ : Type u}
  {ν : Type v}
  {state : MergeState κ ν}
  {n2 : Nat} :
-- imply
  (foundNewRunTraced? state n2).erase = foundNewRun? state n2 := by
-- proof
  unfold foundNewRunTraced? foundNewRun?
  by_cases hempty : state.pending.isEmpty = true
  · rw [if_pos hempty, if_pos hempty]
    rfl
  · rw [if_neg hempty, if_neg hempty, TraceResult.erase_bind,
    TraceResult.erase_pendingRunRead]
    have hnonnegative :
      0 ≤ Int.ofNat (state.pending.size - 1) := Int.natCast_nonneg _
    rw [if_pos hnonnegative]
    have htoi :
      (Int.ofNat (state.pending.size - 1)).toNat =
        state.pending.size - 1 := rfl
    rw [htoi]
    cases htop : state.pending[state.pending.size - 1]? with
    | none => simp [TraceResult.erase_failure]
    | some top =>
      simp only [Option.bind_some]
      let guard :=
        ((!state.listlen.msb) && decide (state.basekeys ≤ top.base) &&
          (0 : PySSize).slt top.len && decide (0 < n2) &&
          decide (n2 ≤ PY_SSIZE_T_MAX) &&
          decide (top.base - state.basekeys + top.len.toNat + n2 ≤
            state.listlen.toNat))
      by_cases hguard : guard = true
      · have hguard' :
        ((!state.listlen.msb) && decide (state.basekeys ≤ top.base) &&
          (0 : PySSize).slt top.len && decide (0 < n2) &&
          decide (n2 ≤ PY_SSIZE_T_MAX) &&
          decide (top.base - state.basekeys + top.len.toNat + n2 ≤
            state.listlen.toNat)) = true := hguard
        simp only [hguard', if_true]
        let powered := powerloopTraced
          (BitVec.ofNat 64 (top.base - state.basekeys)) top.len
          (BitVec.ofNat 64 n2) state.listlen
        by_cases hstopped : (!powered.stopped) = true
        · have hstopped' :
          (!(powerloopTraced
            (BitVec.ofNat 64 (top.base - state.basekeys)) top.len
            (BitVec.ofNat 64 n2) state.listlen).stopped) = true :=
          hstopped
          simp only [hstopped', if_true]
          simp [TraceResult.erase_markFuelExhausted]
          rfl
        · have hstopped' : ¬
          (!(powerloopTraced
            (BitVec.ofNat 64 (top.base - state.basekeys)) top.len
            (BitVec.ofNat 64 n2) state.listlen).stopped) = true :=
          hstopped
          simp only [hstopped']
          exact erase_foundNewRunLoopTraced_of_mergeAt (fun _ _ => erase_mergeAtTraced)
            _ _ _
      · have hguard' : ¬
        ((!state.listlen.msb) && decide (state.basekeys ≤ top.base) &&
          (0 : PySSize).slt top.len && decide (0 < n2) &&
          decide (n2 ≤ PY_SSIZE_T_MAX) &&
          decide (top.base - state.basekeys + top.len.toNat + n2 ≤
            state.listlen.toNat)) = true := hguard
        simp only [hguard']
        rfl

end CPythonListsort


-- created on 2026-10-23
