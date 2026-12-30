import Mathlib
import Initialize.Tactic.Attr.Basic
open scoped ArithmeticFunction.sigma
open Finset


private lemma eisInt_not_dvd_den_shift {ℓ : ℕ} [Fact ℓ.Prime] (h₀ : ℓ ≥ 5) :
  ¬ ℓ ∣ (bernoulli (ℓ - 1) + 1 / (ℓ : ℚ)).den := by
  have hℓp : ℓ.Prime := Fact.out
  obtain ⟨m, hm⟩ := hℓp.odd_of_ne_two (by omega)
  set k₀ := (ℓ - 1) / 2 with hk₀def
  have h2k₀ : 2 * k₀ = ℓ - 1 := by omega
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k₀
  rw [h2k₀] at hz
  have hrange : ℓ - 1 + 2 = ℓ + 1 := by omega
  rw [hrange] at hz
  set S := {p ∈ range (ℓ + 1) | p.Prime ∧ p - 1 ∣ ℓ - 1} with hSdef
  have hℓS : ℓ ∈ S := by
    simp only [hSdef, mem_filter, mem_range]
    exact ⟨Nat.lt_succ_self ℓ, hℓp, dvd_refl _⟩
  have hsplit := (add_sum_erase S (fun p => (1 : ℚ) / (p : ℚ)) hℓS).symm
  rw [hsplit] at hz
  have hz' : bernoulli (ℓ - 1) + 1 / (ℓ : ℚ) =
      (z : ℚ) - ∑ p ∈ S.erase ℓ, (1 : ℚ) / (p : ℚ) := by
    linarith [hz]
  rw [hz', Rat.intCast_sub_den]
  have hdendvd := Rat.den_sum_dvd_prod_den (S.erase ℓ) (fun p => (1 : ℚ) / (p : ℚ))
  have hcop : (∏ p ∈ S.erase ℓ, ((1 : ℚ) / (p : ℚ)).den).Coprime ℓ := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    have hpS : p ∈ S := Finset.mem_of_mem_erase hp
    have hpne : p ≠ ℓ := Finset.ne_of_mem_erase hp
    have hpp : p.Prime := (mem_filter.mp hpS).2.1
    have : ((1 : ℚ) / (p : ℚ)).den = p := by simp [hpp.ne_zero]
    rw [this]
    exact (Nat.coprime_primes hpp hℓp).mpr hpne
  intro hdvd
  exact (Nat.Prime.coprime_iff_not_dvd hℓp).mp
    (Nat.Coprime.of_dvd_left hdendvd hcop).symm hdvd

private lemma ModularCurve.StarBank.eisInt_dvd_den {ℓ : ℕ} [Fact ℓ.Prime] (h₀ : ℓ ≥ 5) :
  ℓ ∣ (bernoulli (ℓ - 1)).den := by
  have hℓp : ℓ.Prime := Fact.out
  have hshift := eisInt_not_dvd_den_shift h₀
  have hℓden : ((1 : ℚ) / (ℓ : ℚ)).den = ℓ := by simp [hℓp.ne_zero]
  apply ((hℓp.dvd_mul).mp _).resolve_left hshift
  have h := Rat.sub_den_dvd (bernoulli (ℓ - 1) + 1 / (ℓ : ℚ)) (bernoulli (ℓ - 1))
  have hsimp : bernoulli (ℓ - 1) + 1 / (ℓ : ℚ) - bernoulli (ℓ - 1) = 1 / (ℓ : ℚ) := by ring
  rwa [hsimp, hℓden] at h

private lemma ModularCurve.StarBank.eisInt_not_dvd_num {ℓ : ℕ} [Fact ℓ.Prime] (h₀ : ℓ ≥ 5) :
  ¬ (ℓ : ℤ) ∣ (bernoulli (ℓ - 1)).num := by
  intro hdvd
  have hden := ModularCurve.StarBank.eisInt_dvd_den h₀
  have hnum : ℓ ∣ (bernoulli (ℓ - 1)).num.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  have hcop := (bernoulli (ℓ - 1)).reduced
  have hgcd : ℓ ∣ Nat.gcd (bernoulli (ℓ - 1)).num.natAbs (bernoulli (ℓ - 1)).den :=
    Nat.dvd_gcd hnum hden
  unfold Nat.Coprime at hcop
  rw [hcop] at hgcd
  exact (Nat.Prime.one_lt (Fact.out : ℓ.Prime)).ne' (Nat.dvd_one.mp hgcd)

private lemma ModularCurve.StarBank.eisInt_bernoulli_ne_zero
  {ℓ : ℕ} [Fact ℓ.Prime] (h₀ : ℓ ≥ 5) : bernoulli (ℓ - 1) ≠ 0 := by
  intro h
  have := ModularCurve.StarBank.eisInt_dvd_den h₀
  rw [h, Rat.den_zero] at this
  exact (Nat.Prime.one_lt (Fact.out : ℓ.Prime)).ne' (Nat.dvd_one.mp this)

private lemma ModularCurve.StarBank.eisInt_coeff {ℓ : ℕ} [Fact ℓ.Prime] (h₀ : ℓ ≥ 5)
  (h₁ : ℓ - 1 ≥ 3) (m : ℕ) :
  ∃ z : ℤ, ((bernoulli (ℓ - 1)).num : ℂ)
    * (UpperHalfPlane.qExpansion 1 (ModularForm.E h₁)).coeff m = ↑z
      ∧ (m = 0 → z = (bernoulli (ℓ - 1)).num) ∧ (m ≥ 1 → (ℓ : ℤ) ∣ z) := by
  classical
  have hℓp : ℓ.Prime := Fact.out
  have hkeven : Even (ℓ - 1) := by
    obtain ⟨c, hc⟩ := hℓp.odd_of_ne_two (by omega); exact ⟨c, by omega⟩
  set B := bernoulli (ℓ - 1) with hBdef
  have hB0 : B ≠ 0 := ModularCurve.StarBank.eisInt_bernoulli_ne_zero h₀
  have hcoeff := EisensteinSeries.E_qExpansion_coeff h₁ hkeven m
  obtain hm0 | hm1 := Nat.eq_zero_or_pos m
  ·
    subst hm0
    refine ⟨B.num, ?_, fun _ => rfl, by omega⟩
    rw [hcoeff]; simp
  ·
    have hm1' : m ≠ 0 := hm1.ne'
    rw [hcoeff, if_neg hm1']
    refine ⟨-(2 * (↑(ℓ - 1) : ℤ) * (↑B.den : ℤ) * (↑(σ (ℓ - 1 - 1) m) : ℤ)), ?_, ?_, ?_⟩
    ·
      have hnum : (B.num : ℂ) ≠ 0 := by
        exact_mod_cast Rat.num_ne_zero.mpr hB0
      have hcast : ((B : ℚ) : ℂ) = (B.num : ℂ) / (B.den : ℂ) := by
        exact_mod_cast Rat.cast_def (K := ℂ) B
      rw [hcast]
      have hden0 : (B.den : ℂ) ≠ 0 := by
        exact_mod_cast B.den_ne_zero
      field_simp
      push_cast
      ring
    ·
      intro h; omega
    ·
      intro _
      exact dvd_neg.mpr (((Int.natCast_dvd_natCast.mpr
        (ModularCurve.StarBank.eisInt_dvd_den h₀)).mul_left _).mul_right _)

private lemma ModularCurve.StarBank.eisInt_series {ℓ : ℕ} [Fact ℓ.Prime] (h₀ : ℓ ≥ 5)
  (h₁ : ℓ - 1 ≥ 3) :
  ∃ T : PowerSeries ℤ,
    T.map (Int.castRingHom ℂ)
      = ((bernoulli (ℓ - 1)).num : ℂ) • UpperHalfPlane.qExpansion 1 (⇑(ModularForm.E h₁))
    ∧ PowerSeries.constantCoeff T = (bernoulli (ℓ - 1)).num
    ∧ ∀ m, m ≥ 1 → (ℓ : ℤ) ∣ T.coeff m := by
  classical
  refine ⟨PowerSeries.mk fun m => (ModularCurve.StarBank.eisInt_coeff h₀ h₁ m).choose,
    ?_, ?_, ?_⟩
  ·
    ext m
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_smul, smul_eq_mul]
    exact (ModularCurve.StarBank.eisInt_coeff h₀ h₁ m).choose_spec.1.symm
  ·
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact (ModularCurve.StarBank.eisInt_coeff h₀ h₁ 0).choose_spec.2.1 rfl
  ·
    intro m hm
    rw [PowerSeries.coeff_mk]
    exact (ModularCurve.StarBank.eisInt_coeff h₀ h₁ m).choose_spec.2.2 hm

example : ¬ (7 : ℤ) ∣ (-240 : ℤ) := by decide

open scoped ArithmeticFunction.sigma
open Finset in
/--
[ModularCurve_StarBank_eisInt_not_dvd_num](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_ModularCurve_StarBank_eisInt_not_dvd_num.lean)
-/
@[path]
private lemma main
  {ℓ : ℕ} [Fact ℓ.Prime]
-- given
  (h₀ : ℓ ≥ 5) :
-- imply
  ¬ (ℓ : ℤ) ∣ (bernoulli (ℓ - 1)).num :=
-- proof
  ModularCurve.StarBank.eisInt_not_dvd_num h₀


-- created on 2026-10-23
-- updated on 2026-12-30
