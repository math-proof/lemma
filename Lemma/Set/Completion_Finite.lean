import Mathlib
import Instance.DedekindDomain_AdicValuation_InlineSpecific
import Lemma.Real.WithZeroMulIntValued
import Instance.Mathlib_LinearAlgebra_Countable
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

section

variable (K : Type*) [Field K] [NumberField K]

open NumberField

example (I : Ideal (𝓞 K)) (hI : I ≠ 0) : Finite ((𝓞 K) ⧸ I) :=
  Ideal.finiteQuotientOfFreeOfNeBot I hI

open IsDedekindDomain

variable (v : HeightOneSpectrum (𝓞 K))

open IsLocalRing


lemma NumberField.isCompactAdicCompletionIntegers :
    IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
  rw [isCompact_iff_compactSpace]
  refine Valued.WithZeroMulInt.integer_compactSpace (v.adicCompletion K) ?_ (v.valuedAdicCompletion_surjective K)
  let f : (𝓞 K ⧸ v.asIdeal) →+* ResidueField (v.adicCompletionIntegers K) :=
    Ideal.quotientMap _ (algebraMap _ _) <| le_of_eq Ideal.LiesOver.over
  let := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  apply Finite.of_surjective f
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (p := maximalIdeal ↥(v.adicCompletionIntegers K)) z
  have h := v.denseRange_algebraMap (K := K) x.val
  rw [mem_closure_iff_nhds] at h
  obtain ⟨_, hy, y, rfl⟩ := h {t | Valued.v (t - x.val) < 1} (by
    rw [Valued.mem_nhds]
    refine ⟨1, ?_⟩
    simp [Valuation.restrict_lt_iff_lt_embedding])
  change Valued.v (algebraMap K (v.adicCompletion K) y - x.val) < 1 at hy
  have hy1 : v.valuation K y ≤ 1 := by
    rw [← v.valuedAdicCompletion_eq_valuation']
    simpa only [sub_add_cancel] using! (Valued.v.map_add _ _).trans (max_le hy.le x.2)
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hy1 1
  refine ⟨Ideal.Quotient.mk _ a, ?_⟩
  change Ideal.Quotient.mk (maximalIdeal ↥(v.adicCompletionIntegers K)) (algebraMap (𝓞 K) (v.adicCompletionIntegers K) a) = Ideal.Quotient.mk _ x
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  refine (Valuation.mem_maximalIdeal_iff (v.adicCompletion K) Valued.v).mpr ?_
  rw [← v.valuedAdicCompletion_eq_valuation'] at ha
  change Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a - y)) < 1 at ha
  rw [map_sub] at ha
  simpa only [sub_add_sub_cancel] using! lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt ha hy)

lemma NumberField.isOpenAdicCompletionIntegers :
    IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
  Valued.isOpen_valuationSubring _


end
