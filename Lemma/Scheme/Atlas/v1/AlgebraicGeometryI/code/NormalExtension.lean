module
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.NormalExtension


/--
[HeightOnePrime.ne_bot](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/NormalExtension.lean)
-/
@[path]
private lemma main
  [CommRing A]
  [IsDomain A]
  {p : AlgebraicHartogs.HeightOnePrime A} :
-- imply
  p.asIdeal ≠ ⊥ := by
-- proof
  intro h
  have h0 : (⊥ : Ideal A).height = 0 := Ideal.height_eq_zero_iff_eq_bot.mpr rfl
  have habs := p.height_eq; rw [h] at habs; simp [h0] at habs

/--
[exists_height_one_prime_containing](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/NormalExtension.lean)
-/
@[path]
private lemma exists_height_one_prime_containing
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  {a : A}
-- given
  (ha_ne : a ≠ 0)
  (ha_nu : ¬IsUnit a) :
-- imply
  ∃ p : AlgebraicHartogs.HeightOnePrime A, a ∈ p.asIdeal := by
-- proof
  obtain ⟨m, hm, hle⟩ :=
    Ideal.exists_le_maximal _ (fun h => ha_nu (Ideal.span_singleton_eq_top.mp h))
  have : m.IsPrime := hm.isPrime
  obtain ⟨q, hq_min, _⟩ := Ideal.exists_minimalPrimes_le (J := m) hle
  have hq_prime := hq_min.isPrime
  have ha_q : a ∈ q := hq_min.1.2 (Ideal.mem_span_singleton_self a)
  have hq_le : q.height ≤ 1 := by
    have : Submodule.IsPrincipal (Ideal.span ({a} : Set A)) := ⟨⟨a, by simp⟩⟩
    exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hq_min
  have hq_ge : 1 ≤ q.height := by
    rw [Order.one_le_iff_ne_zero]
    intro h0
    have hq_bot := Ideal.height_eq_zero_iff_eq_bot.mp h0
    exact ha_ne (Ideal.mem_bot.mp (hq_bot ▸ ha_q))
  exact ⟨⟨q, hq_prime, le_antisymm hq_le hq_ge⟩, ha_q⟩

/--
[mem_of_mem_all_prime_localizations](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/NormalExtension.lean)
-/
@[path]
private lemma mem_of_mem_all_prime_localizations
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {x : K}
-- given
  (hx : ∀ v : PrimeSpectrum A, x ∈ Localization.subalgebra.ofField K v.asIdeal.primeCompl v.asIdeal.primeCompl_le_nonZeroDivisors) :
-- imply
  x ∈ Set.range (algebraMap A K) :=
-- proof
  Algebra.mem_bot.mp ((PrimeSpectrum.iInf_localization_eq_bot A K) ▸ (Algebra.mem_iInf.mpr hx))

/--
[height_eq_one_of_prime_ne_bot](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/NormalExtension.lean)
-/
@[path]
private lemma height_eq_one_of_prime_ne_bot_eq
  [CommRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  [IsDedekindDomain A]
  {p : Ideal A} [p.IsPrime]
-- given
  (hne : p ≠ ⊥) :
-- imply
  p.height = 1 := by
-- proof
  apply AlgebraicHartogs.height_eq_one_of_prime_ne_bot p hne

/--
[algebraicHartogs_dedekind](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/NormalExtension.lean)
-/
@[path]
private lemma algebraicHartogs_dedekind_eq
  [CommRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  [IsDedekindDomain A]
  {x : K}
-- given
  (hx : ∀ v : IsDedekindDomain.HeightOneSpectrum A, x ∈ Localization.subalgebra.ofField K v.asIdeal.primeCompl v.asIdeal.primeCompl_le_nonZeroDivisors) :
-- imply
  x ∈ Set.range (algebraMap A K) := by
-- proof
  apply AlgebraicHartogs.algebraicHartogs_dedekind x hx


-- created on 2026-10-23
-- updated on 2026-12-14
