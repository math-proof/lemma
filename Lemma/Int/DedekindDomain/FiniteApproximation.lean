module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open UniqueFactorizationMonoid IsDedekindDomain Ideal Finset
open scoped nonZeroDivisors


/--
[Ideal.exists_elem_eq_valuation_at_primes](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/DedekindDomain/FiniteApproximation.lean)
-/
@[path]
private lemma main
  [CommRing A] [IsDedekindDomain A]
  {s : Finset ι}
  {p : ι → HeightOneSpectrum A}
  {I : Ideal A}
-- given
  (h₀ : I ≠ ⊥) :
-- imply
  ∃ x ∈ I, x ≠ (0 : A) ∧
    ∀ i ∈ s,
    let e := Multiset.count (normalize (p i).asIdeal) (normalizedFactors I)
    x ∈ (p i).asIdeal ^ e ∧ x ∉ (p i).asIdeal ^ (e + 1) := by
-- proof
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  ·
    obtain ⟨x, hx, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₀
    exact ⟨x, hx, hx_ne, fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hle : I * ∏ i ∈ s, (p i).asIdeal ≤ I := calc
    _ ≤ I * ⊤ := by gcongr; exact le_top
    _ = I := mul_top I
  have hne : I * ∏ i ∈ s, (p i).asIdeal ≠ ⊥ :=
    mul_ne_zero h₀ (Finset.prod_ne_zero_iff.mpr (fun i _ => (p i).ne_bot))
  obtain ⟨a, ha_sup⟩ := IsDedekindDomain.exists_sup_span_eq hle hne
  have hmem : a ∈ I :=
    (Ideal.span_le.trans Set.singleton_subset_iff).mp (ha_sup ▸ le_sup_right)
  have ha_ne : a ≠ 0 := by
    intro h
    rw [h, Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq] at ha_sup
    obtain ⟨j, hj⟩ := hs
    have heq : I * ∏ i ∈ s, (p i).asIdeal = I * ⊤ := by rw [ha_sup, mul_top]
    have htop : ∏ i ∈ s, (p i).asIdeal = ⊤ := mul_left_cancel₀ h₀ heq
    refine (p j).isPrime.ne_top (le_antisymm le_top ?_)
    simpa only [← htop, ← s.mul_prod_erase _ hj] using Ideal.mul_le_left
  refine ⟨a, hmem, ha_ne, fun i hi => ?_⟩
  have hirr : Irreducible (p i).asIdeal :=
    (Ideal.prime_of_isPrime (p i).ne_bot (p i).isPrime).irreducible
  set e := Multiset.count (normalize (p i).asIdeal) (normalizedFactors I)
  have h_le : I ≤ (p i).asIdeal ^ e := by
    rw [← Ideal.dvd_iff_le, pow_dvd_iff_le_emultiplicity,
      emultiplicity_eq_count_normalizedFactors hirr h₀]
  refine ⟨h_le hmem, fun ha_in => ?_⟩
  have h_sup_le : (I * ∏ j ∈ s, (p j).asIdeal) ⊔ Ideal.span {a} ≤
      (p i).asIdeal ^ (e + 1) := by
    apply sup_le
    ·
      rw [pow_succ]; gcongr
      simpa only [← s.mul_prod_erase _ hi] using Ideal.mul_le_left
    · exact (Ideal.span_le.trans Set.singleton_subset_iff).mpr ha_in
  have h_le_succ : I ≤ (p i).asIdeal ^ (e + 1) := ha_sup ▸ h_sup_le
  have h_dvd : (p i).asIdeal ^ (e + 1) ∣ I := by
    rwa [Ideal.dvd_iff_le]
  have h_count_le := pow_dvd_iff_le_emultiplicity.mp h_dvd
  rw [emultiplicity_eq_count_normalizedFactors hirr h₀] at h_count_le
  have : e + 1 ≤ e := by exact_mod_cast h_count_le
  omega

/--
[FractionalIdeal.exists_elem_eq_valuation_at_primes](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/DedekindDomain/FiniteApproximation.lean)
-/
@[path]
private lemma main_fractional
  [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {s : Finset ι}
  {p : ι → HeightOneSpectrum A}
  {I : FractionalIdeal A⁰ K}
-- given
  (h₀ : I ≠ 0) :
-- imply
  ∃ x ∈ I, x ≠ (0 : K) ∧
    ∀ i ∈ s,
    FractionalIdeal.count K (p i) (FractionalIdeal.spanSingleton A⁰ x) =
    FractionalIdeal.count K (p i) I := by
-- proof
  obtain ⟨a, J, ha, haJ⟩ := I.exists_eq_spanSingleton_mul
  have hJ : J ≠ ⊥ := FractionalIdeal.ideal_factor_ne_zero h₀ haJ
  obtain ⟨y, hy, hy0, hval⟩ :=
    main (s := s) (p := p) (I := J) hJ
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have haK : algebraMap A K a ≠ 0 := by
    intro h
    apply ha
    exact hinj (by simpa using h)
  have hyK : algebraMap A K y ≠ 0 := by
    intro h
    apply hy0
    exact hinj (by simpa using h)
  have hx_ne : (algebraMap A K a)⁻¹ * algebraMap A K y ≠ 0 :=
    mul_ne_zero (inv_ne_zero haK) hyK
  refine ⟨(algebraMap A K a)⁻¹ * algebraMap A K y, ?_, hx_ne, ?_⟩
  ·
    simpa only [haJ, FractionalIdeal.mem_singleton_mul] using
      ⟨algebraMap A K y, FractionalIdeal.mem_coeIdeal_of_mem A⁰ hy, rfl⟩
  ·
    intro i hi
    simp only [normalize_eq] at hval
    obtain ⟨hmem, hnot⟩ := hval i hi
    have hspan_le : Ideal.span {y} ≤ (p i).asIdeal ^
      Multiset.count (p i).asIdeal (normalizedFactors J) :=
      (Ideal.span_le.trans Set.singleton_subset_iff).mpr hmem
    have hspan_not : ¬ Ideal.span {y} ≤ (p i).asIdeal ^
      (Multiset.count (p i).asIdeal (normalizedFactors J) + 1) :=
      fun hcon => hnot (hcon (Ideal.subset_span rfl))
    have := (p i).isPrime
    have hcount_span : Multiset.count (p i).asIdeal
      (normalizedFactors (Ideal.span {y})) =
      Multiset.count (p i).asIdeal (normalizedFactors J) :=
      Ideal.count_normalizedFactors_eq hspan_le hspan_not
    have hspan_ne : Ideal.span {y} ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    have hassoc : (Associates.mk (p i).asIdeal).count
      (Associates.mk (Ideal.span {y})).factors =
      (Associates.mk (p i).asIdeal).count (Associates.mk J).factors := by
      rw [Ideal.count_associates_factors_eq hspan_ne (p i).isPrime (p i).ne_bot,
        Ideal.count_associates_factors_eq hJ (p i).isPrime (p i).ne_bot,
        hcount_span]
    have hprin : FractionalIdeal.spanSingleton A⁰
      ((algebraMap A K a)⁻¹ * algebraMap A K y) =
      FractionalIdeal.spanSingleton A⁰ (algebraMap A K a)⁻¹ * FractionalIdeal.spanSingleton A⁰
        (algebraMap A K y) := by
      rw [← map_mul]
    have hcoe : FractionalIdeal.spanSingleton A⁰ (algebraMap A K y) =
      (Ideal.span {y} : FractionalIdeal A⁰ K) := by
      rw [FractionalIdeal.coeIdeal_span_singleton]
    have hPrincipalRepresentation :
      FractionalIdeal.spanSingleton A⁰
        ((algebraMap A K a)⁻¹ * algebraMap A K y) =
      FractionalIdeal.spanSingleton A⁰ (algebraMap A K a)⁻¹ * (Ideal.span {y} :
        FractionalIdeal A⁰ K) := by
      rw [hprin, hcoe]
    have hPrincipal :
      FractionalIdeal.spanSingleton A⁰
        ((algebraMap A K a)⁻¹ * algebraMap A K y) ≠ 0 :=
      FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx_ne
    have hcount_prin :=
      FractionalIdeal.count_well_defined K (p i) hPrincipal hPrincipalRepresentation
    have hcount_I := FractionalIdeal.count_well_defined K (p i) h₀ haJ
    rw [hcount_prin, hcount_I, hassoc]

public abbrev Ideal.exists_elem_eq_valuation_at_primes
  [CommRing A] [IsDedekindDomain A]
  {s : Finset ι}
  {ps : ι → HeightOneSpectrum A}
  {I : Ideal A}
  (hI : I ≠ ⊥) :=
  main (s := s) (p := ps) (I := I) hI

public abbrev FractionalIdeal.exists_elem_eq_valuation_at_primes
  [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {s : Finset ι}
  {ps : ι → HeightOneSpectrum A}
  {I : FractionalIdeal A⁰ K}
  (hI : I ≠ 0) :=
  main_fractional (s := s) (p := ps) (I := I) hI


-- created on 2026-10-20
-- updated on 2026-12-17
