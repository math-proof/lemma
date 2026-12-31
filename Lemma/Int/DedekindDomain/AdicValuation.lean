module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.RingTheory.DedekindDomain.AdicValuation
open IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[valuationSubringAtPrime_eq_comap_adicCompletionIntegers](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/DedekindDomain/AdicValuation.lean)
-/
@[path]
private lemma main
  [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {v : HeightOneSpectrum R} :
-- imply
  (valuationSubringAtPrime (K := K) v).toSubring =
      Subring.comap (algebraMap K (adicCompletion K v))
        (adicCompletionIntegers K v).toSubring := by
-- proof
  ext x
  simp only [Subring.mem_comap, ValuationSubring.mem_toSubring]
  simp only [valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff]
  rw [mem_adicCompletionIntegers]
  change (valuation K v) x ≤ 1 ↔ Valued.v (x : adicCompletion K v) ≤ 1
  rw [valuedAdicCompletion_eq_valuation']


-- created on 2026-10-20
-- updated on 2026-12-30