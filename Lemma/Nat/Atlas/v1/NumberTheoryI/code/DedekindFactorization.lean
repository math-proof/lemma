import Initialize.Tactic.Attr.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
open IsDedekindDomain
open scoped nonZeroDivisors


/--
[FractionalIdeal.unique_factorization_exists](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DedekindFactorization.lean)
-/
@[path]
private lemma main
  [CommRing R]
  [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K}
-- given
  (hI : I ≠ 0) :
-- imply
  ∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ I.count K v = I :=
-- proof
  FractionalIdeal.finprod_heightOneSpectrum_factorization' K hI

lemma FractionalIdeal.unique_factorization_exists
  [CommRing R]
  [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K}
-- given
  (hI : I ≠ 0) :
-- imply
  ∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ I.count K v = I :=
-- proof
  main (K := K) hI

/--
[FractionalIdeal.unique_factorization_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DedekindFactorization.lean)
-/
@[path]
private lemma unique_factorization_unique
  [CommRing R]
  [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K}
  {e : HeightOneSpectrum R → ℤ}
-- given
  (he : ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite, e v = 0)
  (hprod : ∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ e v = I)
  (v : HeightOneSpectrum R) :
-- imply
  e v = I.count K v := by
-- proof
  simpa only [hprod] using (FractionalIdeal.count_finprod K v e he).symm

lemma FractionalIdeal.unique_factorization_unique
  [CommRing R]
  [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K}
  {e : HeightOneSpectrum R → ℤ}
-- given
  (he : ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite, e v = 0)
  (hprod : ∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ e v = I)
  (v : HeightOneSpectrum R) :
-- imply
  e v = I.count K v :=
-- proof
  _root_.unique_factorization_unique (K := K) (e := e) he hprod v

/--
[FractionalIdeal.unique_factorization](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DedekindFactorization.lean)
-/
@[path]
private lemma unique_factorization
  [CommRing R]
  [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K}
-- given
  (hI : I ≠ 0) :
-- imply
  (∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ I.count K v = I) ∧ (∀ e : HeightOneSpectrum R → ℤ, (∀ᶠ v : HeightOneSpectrum R in Filter.cofinite, e v = 0) → (∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ e v = I) → ∀ v : HeightOneSpectrum R, e v = I.count K v) :=
-- proof
  ⟨main (K := K) hI,
    fun e he hprod v => unique_factorization_unique (K := K) (e := e) he hprod v⟩

lemma FractionalIdeal.unique_factorization
  [CommRing R]
  [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K}
-- given
  (hI : I ≠ 0) :
-- imply
  (∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ I.count K v = I) ∧ (∀ e : HeightOneSpectrum R → ℤ, (∀ᶠ v : HeightOneSpectrum R in Filter.cofinite, e v = 0) → (∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ e v = I) → ∀ v : HeightOneSpectrum R, e v = I.count K v) :=
-- proof
  _root_.unique_factorization (K := K) hI


-- created on 2026-10-23
-- updated on 2026-12-13
