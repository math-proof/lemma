module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.Lec5DimensionTheory.Part2
open Set


public abbrev irreducible_curves_homeomorphic
  {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y]
-- given
  (hX : ProperClosedFinite X)
  (hY : ProperClosedFinite Y)
  (hcard : Cardinal.mk X = Cardinal.mk Y) :
-- imply
  Nonempty (X ≃ₜ Y) := by
-- proof
  rw [Cardinal.eq] at hcard
  obtain ⟨e⟩ := hcard
  exact ⟨Homeomorph.ofEquivProperClosedFinite hX hY e⟩

public abbrev WithBot.le_zero_of_add_one_le_one
  {x : WithBot ℕ∞}
-- given
  (h : x + 1 ≤ 1) :
-- imply
  x ≤ 0 := by
-- proof
  match x, h with
  | ⊥, _ => exact bot_le
  | (y : ℕ∞), h =>
    show (↑y : WithBot ℕ∞) ≤ ↑(0 : ℕ∞); rw [WithBot.coe_le_coe]
    match y with
    | ⊤ =>
      exfalso
      have h1 : (↑(⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ↑(⊤ : ℕ∞) := by
        show (↑(⊤ : ℕ∞) : WithBot ℕ∞) + ↑(1 : ℕ∞) = ↑(⊤ : ℕ∞)
        rw [← WithBot.coe_add]; simp
      rw [h1, show (1 : WithBot ℕ∞) = ↑((1 : ℕ) : ℕ∞) from rfl, WithBot.coe_le_coe] at h
      simp at h
    | (n : ℕ) =>
      show (↑n : ℕ∞) ≤ 0
      have hconv : (↑(↑n : ℕ∞) : WithBot ℕ∞) + 1 = ↑((↑(n + 1) : ℕ∞)) := by
        show (↑(↑n : ℕ∞) : WithBot ℕ∞) + ↑(1 : ℕ∞) = _; rw [← WithBot.coe_add]; norm_cast
      rw [hconv, show (1 : WithBot ℕ∞) = ↑((1 : ℕ) : ℕ∞) from rfl, WithBot.coe_le_coe] at h
      norm_cast at h ⊢; omega

public abbrev isArtinianRing_quotient_of_dim_le_one
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  {I : Ideal A}
-- given
  (hdim : ringKrullDim A ≤ 1)
  (hI : I ≠ ⊥) :
-- imply
  IsArtinianRing (A ⧸ I) := by
-- proof
  have ⟨g, hgI, hg0⟩ : ∃ g ∈ I, g ≠ (0 : A) := by
    by_contra h; push Not at h; apply hI
    ext x; simp; exact ⟨h x, fun hx => hx ▸ I.zero_mem⟩
  have h2 : ringKrullDim (A ⧸ Ideal.span {g}) ≤ 0 :=
    _root_.WithBot.le_zero_of_add_one_le_one
      (le_trans (ringKrullDim_quotient_succ_le_of_nonZeroDivisor
        (mem_nonZeroDivisors_of_ne_zero hg0)) hdim)
  have hgI' : Ideal.span {g} ≤ I := by rwa [Ideal.span_le, Set.singleton_subset_iff]
  have hdim0 : Ring.KrullDimLE 0 (A ⧸ I) := ⟨le_trans (ringKrullDim_le_of_surjective
    (Ideal.Quotient.factor hgI') (Ideal.Quotient.factor_surjective hgI')) h2⟩
  have hnoeth : IsNoetherianRing (A ⧸ I) := Ideal.Quotient.isNoetherianRing I
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

public abbrev zeroLocus_finite_of_dim_le_one
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  {I : Ideal A}
-- given
  (hdim : ringKrullDim A ≤ 1)
  (hI : I ≠ ⊥) :
-- imply
  (PrimeSpectrum.zeroLocus (I : Set A)).Finite := by
-- proof
  let _ : IsArtinianRing (A ⧸ I) := _root_.isArtinianRing_quotient_of_dim_le_one hdim hI
  have hfin : (minimalPrimes (A ⧸ I)).Finite :=
    minimalPrimes.finite_of_isNoetherianRing (A ⧸ I)
  apply I.primeSpectrumQuotientOrderIsoZeroLocus.toEquiv.finite_iff.mp
  apply Set.finite_univ_iff.mp
  refine Set.Finite.of_finite_image (f := PrimeSpectrum.asIdeal) ?_ (fun p _ q _ hpq => ?_)
  ·
    apply hfin.subset
    intro J hJ
    obtain ⟨p, _, hp⟩ := hJ
    rw [← hp]
    exact @Ideal.mem_minimalPrimes_of_krullDimLE_zero (A ⧸ I) _ _ p.asIdeal p.2
  · exact PrimeSpectrum.ext hpq

public abbrev properClosedFinite_primeSpectrum_of_dim_le_one
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
-- given
  (hdim : ringKrullDim A ≤ 1) :
-- imply
  ProperClosedFinite (PrimeSpectrum A) := by
-- proof
  intro S hS hne
  have hS_eq : S = PrimeSpectrum.zeroLocus ↑(PrimeSpectrum.vanishingIdeal S) := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hS.closure_eq]
  have hI_ne : PrimeSpectrum.vanishingIdeal S ≠ ⊥ := by
    intro h; apply hne; rw [hS_eq, h, PrimeSpectrum.zeroLocus_bot]
  rw [hS_eq]
  exact _root_.zeroLocus_finite_of_dim_le_one hdim hI_ne

public abbrev continuous_of_injective_of_T1_properClosedFinite_eq
  [TopologicalSpace X]
  [TopologicalSpace Y]
  [T1Space X]
  {f : X → Y}
-- given
  (hY : ProperClosedFinite Y)
  (hf_inj : f.Injective) :
-- imply
  Continuous f := by
-- proof
  apply continuous_of_injective_of_T1_properClosedFinite hY hf_inj

/--
[irreducible_curves_homeomorphic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec5DimensionTheory.lean)
-/
@[path]
private lemma main
  {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y]
-- given
  (h : ProperClosedFinite X)
  (h₀ : ProperClosedFinite Y)
  (h₁ : Cardinal.mk X = Cardinal.mk Y) :
-- imply
  Nonempty (X ≃ₜ Y) :=
-- proof
  _root_.irreducible_curves_homeomorphic h h₀ h₁

/--
[WithBot.le_zero_of_add_one_le_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec5DimensionTheory.lean)
-/
@[path]
private lemma le_zero_of_add_one_le_one_path
  {x : WithBot ℕ∞}
-- given
  (h : x + 1 ≤ 1) :
-- imply
  x ≤ 0 :=
-- proof
  _root_.WithBot.le_zero_of_add_one_le_one h

/--
[isArtinianRing_quotient_of_dim_le_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec5DimensionTheory.lean)
-/
@[path]
private lemma isArtinianRing_quotient_of_dim_le_one_path
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  {I : Ideal A}
-- given
  (h : ringKrullDim A ≤ 1)
  (h₀ : I ≠ ⊥) :
-- imply
  IsArtinianRing (A ⧸ I) :=
-- proof
  _root_.isArtinianRing_quotient_of_dim_le_one h h₀

/--
[zeroLocus_finite_of_dim_le_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec5DimensionTheory.lean)
-/
@[path]
private lemma zeroLocus_finite_of_dim_le_one_path
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  {I : Ideal A}
-- given
  (h : ringKrullDim A ≤ 1)
  (h₀ : I ≠ ⊥) :
-- imply
  (PrimeSpectrum.zeroLocus (I : Set A)).Finite :=
-- proof
  _root_.zeroLocus_finite_of_dim_le_one h h₀

/--
[properClosedFinite_primeSpectrum_of_dim_le_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec5DimensionTheory.lean)
-/
@[path]
private lemma properClosedFinite_primeSpectrum_of_dim_le_one_path
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
-- given
  (h : ringKrullDim A ≤ 1) :
-- imply
  ProperClosedFinite (PrimeSpectrum A) :=
-- proof
  _root_.properClosedFinite_primeSpectrum_of_dim_le_one h

/--
[continuous_of_injective_of_T1_properClosedFinite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec5DimensionTheory.lean)
-/
@[path]
private lemma continuous_of_injective_of_T1_properClosedFinite_eq_path
  [TopologicalSpace X]
  [TopologicalSpace Y]
  [T1Space X]
  {f : X → Y}
-- given
  (h : ProperClosedFinite Y)
  (h₀ : f.Injective) :
-- imply
  Continuous f :=
-- proof
  _root_.continuous_of_injective_of_T1_properClosedFinite_eq h h₀


-- created on 2026-10-23
-- updated on 2026-12-15
