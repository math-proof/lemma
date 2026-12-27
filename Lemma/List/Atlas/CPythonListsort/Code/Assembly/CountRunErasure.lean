module
public import Def.CPythonListsort.Code.Assembly.CountRunSafety
public import Lemma.List.Atlas.CPythonListsort.Code.Assembly.AccessTrace
public import Theorem.CPythonListsort.Code.Assembly.ReverseSliceSafety.Part3

public section
open CPythonListsort AccessTrace ReverseSlicePhase
attribute [local simp] TraceResult.erase_pure TraceResult.erase_markFuelExhausted

namespace CPythonListsort

lemma erase_sortsliceReverseTraced
  {κ : Type u} {ν : Type v}
  {valuesPresent : Bool} {slice : SortSlice κ ν} {base : Int} {n : Nat} :
  (sortsliceReverseTraced? valuesPresent slice base n).erase = sortsliceReverse? slice base n := by
  cases valuesPresent
  · simp [sortsliceReverseTraced?, sortsliceReverse?, TraceResult.erase_bind, erase_reverseSlicePhaseTraced, TraceResult.erase_pure]
  · unfold sortsliceReverseTraced? sortsliceReverse?
    rw [TraceResult.erase_bind, erase_reverseSlicePhaseTraced]
    cases hresult : reverseSlice? slice base (base + Int.ofNat n) with
    | none => rfl
    | some result =>
      simp only [Option.bind_some, ite_true, erase_reverseSlicePhaseTraced]
      exact hresult

end CPythonListsort

namespace CPythonListsort

/--
[erase_ascendingScanTraced](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/CountRunSafety.lean)
-/
lemma erase_ascendingScanTraced
  {κ : Type u}
  {ν : Type v}
  {fuel : Nat}
  {lt : BoolComparator κ}
  {slice : SortSlice κ ν}
  {base : Int}
  {nremaining n : Nat} :
-- imply
  (ascendingScanTraced? fuel lt slice base nremaining n).erase = ascendingScan? fuel lt slice base nremaining n := by
-- proof
  induction fuel generalizing n with
  | zero =>
    by_cases h : n < nremaining <;>
      simp [ascendingScanTraced?, ascendingScan?, ascendingScanResult, h]
  | succ fuel ih =>
    by_cases h : n < nremaining
    · simp only [ascendingScanTraced?, ascendingScan?, h, ite_true,
      TraceResult.erase_bind, TraceResult.erase_sortSliceKeysRead]
      unfold countRunBindOptionAcross
      cases hprevious : slice.read? (base + Int.ofNat (n - 1)) with
      | none => simp
      | some previous =>
        simp only [Option.bind_some]
        cases hnext : slice.read? (base + Int.ofNat n) with
        | none => simp
        | some next =>
          simp only [Option.bind_some]
          by_cases hcomparison : iflt lt next.key previous.key = true
          · simp [hcomparison, ascendingScanResult]
          · simp [hcomparison, ih]
    · simp [ascendingScanTraced?, ascendingScan?, h, ascendingScanResult]

end CPythonListsort

namespace CPythonListsort

/--
[erase_reverseLastEqualTraced](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/CountRunSafety.lean)
-/
lemma erase_reverseLastEqualTraced
  {κ : Type u}
  {ν : Type v}
  {valuesPresent : Bool}
  {slice : SortSlice κ ν}
  {base : Int}
  {n neq : Nat} :
-- imply
  (reverseLastEqualTraced? valuesPresent slice base n neq).erase = reverseLastEqual? slice base n neq := by
-- proof
  by_cases hzero : neq = 0
  · simp [reverseLastEqualTraced?, reverseLastEqual?, hzero]
  · simp only [reverseLastEqualTraced?, reverseLastEqual?, hzero, ite_false,
    TraceResult.erase_map, erase_sortsliceReverseTraced]
    cases hreverse : sortsliceReverse? slice
      (base + Int.ofNat n - Int.ofNat (neq + 1)) (neq + 1) <;>
      simp

end CPythonListsort

namespace CPythonListsort

private theorem erase_descendingScanTracedForCountRun (fuel : Nat) (valuesPresent : Bool)
    (lt : BoolComparator κ) (slice : SortSlice κ ν) (base : Int)
    (nremaining n neq : Nat) :
    (descendingScanTraced? fuel valuesPresent lt slice base nremaining n neq).erase =
      descendingScan? fuel lt slice base nremaining n neq := by
  induction fuel generalizing slice n neq with
  | zero =>
      by_cases h : n < nremaining <;>
        simp [descendingScanTraced?, descendingScan?, descendingScanResult, h]
  | succ fuel ih =>
      by_cases hactive : n < nremaining
      · simp only [descendingScanTraced?, descendingScan?, hactive, ite_true,
          TraceResult.erase_bind, TraceResult.erase_sortSliceKeysRead,
          bind, Option.bind]
        cases hprevious : slice.read? (base + Int.ofNat (n - 1)) with
        | none => simp
        | some previous =>
            simp only
            cases hnext : slice.read? (base + Int.ofNat n) with
            | none => simp
            | some next =>
                simp only
                by_cases hsmaller : iflt lt next.key previous.key = true
                · rw [ite_eq_left hsmaller]
                  simp only [hsmaller, ite_true]
                  simp only [TraceResult.erase_bind,
                    erase_reverseLastEqualTraced]
                  cases hreverse : reverseLastEqual? slice base n neq with
                  | none => rfl
                  | some reversed =>
                      by_cases hfuel : reversed.fuelExhausted = true
                      · simp [hfuel, descendingScanResult]
                      · simp [hfuel, ih]
                · rw [ite_eq_right hsmaller]
                  simp only [hsmaller]
                  by_cases hlarger : iflt lt previous.key next.key = true
                  · rw [ite_eq_left hlarger]
                    simp only [hlarger, ite_true]
                    rfl
                  · rw [ite_eq_right hlarger]
                    simp only [hlarger]
                    exact ih _ _ _
      · simp [descendingScanTraced?, descendingScan?, hactive,
          descendingScanResult]


/--
[erase_finishDescendingTraced](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/CountRunSafety.lean)
-/
lemma erase_finishDescendingTraced
  {κ : Type u}
  {ν : Type v}
  {state : MergeState κ ν}
  {slice : SortSlice κ ν}
  {base : Int}
  {nremaining n : Nat} :
-- imply
  (finishDescendingTraced? state slice base nremaining n).erase = finishDescending? state slice base nremaining n := by
-- proof
  unfold finishDescendingTraced? finishDescending?
  rw [TraceResult.erase_bind, erase_descendingScanTracedForCountRun]
  cases hdescending : descendingScan? nremaining state.key_compare slice base
    nremaining n 0 with
  | none => rfl
  | some descending =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases hdescendingFuel : descending.fuelExhausted with
    | true => simp only [ite_true, TraceResult.erase_pure]
    | false =>
      simp only [Bool.false_eq_true, ite_false, TraceResult.erase_bind,
        erase_reverseLastEqualTraced]
      cases hequal : reverseLastEqual? descending.slice base descending.length
        descending.equalTail with
      | none => simp only [Option.bind_none]
      | some equalTailReversed =>
        simp only [Option.bind_some]
        cases hequalFuel : equalTailReversed.fuelExhausted with
        | true =>
          simp only [ite_true, TraceResult.erase_pure]
        | false =>
          simp only [Bool.false_eq_true, ite_false,
            TraceResult.erase_bind, erase_sortsliceReverseTraced]
          cases hwhole : sortsliceReverse? equalTailReversed.slice base
            descending.length with
          | none => simp only [Option.bind_none]
          | some wholeReversed =>
            simp only [Option.bind_some]
            cases hwholeFuel : wholeReversed.fuelExhausted with
            | true =>
              simp only [ite_true, TraceResult.erase_pure]
            | false =>
              simp only [Bool.false_eq_true, ite_false,
                TraceResult.erase_map, erase_ascendingScanTraced]
              unfold countRunBindOptionAcross
              cases ascendingScan? nremaining state.key_compare
                wholeReversed.slice base nremaining descending.length <;>
                rfl

end CPythonListsort
