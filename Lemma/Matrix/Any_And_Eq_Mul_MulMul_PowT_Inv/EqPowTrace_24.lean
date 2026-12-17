import Mathlib
import Initialize.Tactic.Attr.Basic
import Syntax.LinearAlgebra.Matrix.Pow
open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup ModularGroup


private lemma det_entries
-- given
  (γ : SL(2, ℤ)) :
-- imply
  γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
-- proof
  have := γ.det_coe
  rwa [Matrix.det_fin_two] at this

private lemma mul_entry
-- given
  (A B : SL(2, ℤ)) (i j : Fin 2) :
-- imply
  (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
-- proof
  show ((A * B : SL(2, ℤ)) : ℤ ^ [2, 2]) i j = _
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma inv_entries
-- given
  (A : SL(2, ℤ)) :
-- imply
  A⁻¹ 0 0 = A 1 1 ∧ A⁻¹ 0 1 = -A 0 1 ∧ A⁻¹ 1 0 = -A 1 0 ∧ A⁻¹ 1 1 = A 0 0 := by
-- proof
  have h : ((A⁻¹ : SL(2, ℤ)) : ℤ ^ [2, 2]) =
      !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h]

private lemma exists_col_eq {p r : ℤ}
-- given
  (h : IsCoprime p r) :
-- imply
  ∃ δ : SL(2, ℤ), δ 0 0 = p ∧ δ 1 0 = r := by
-- proof
  obtain ⟨u, v, huv⟩ := h
  refine ⟨⟨!![p, -v; r, u], ?_⟩, rfl, rfl⟩
  rw [Matrix.det_fin_two_of]
  linear_combination huv

private lemma eq_T_zpow_of_col {M : SL(2, ℤ)}
-- given
  (h₀ : M 0 0 = 1) (h₁ : M 1 0 = 0) :
-- imply
  M = ModularGroup.T ^ M 0 1 := by
-- proof
  have hdet := det_entries M
  rw [h₀, h₁, one_mul, mul_zero, sub_zero] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp_all [ModularGroup.coe_T_zpow]

private lemma exists_isCoprime_fixed {γ : SL(2, ℤ)}
-- given
  (h₀ : (γ : ℤ ^ [2, 2]).trace = 2) (h₁ : γ 1 0 ≠ 0) :
-- imply
  ∃ p r : ℤ, IsCoprime p r ∧
    γ 0 0 * p + γ 0 1 * r = p ∧ γ 1 0 * p + γ 1 1 * r = r := by
-- proof
  rw [Matrix.trace_fin_two] at h₀
  have hdet := det_entries γ
  have hgcd_pos : 0 < Int.gcd (γ 0 0 - 1) (γ 1 0) := by
    obtain h | h := Nat.eq_zero_or_pos (Int.gcd (γ 0 0 - 1) (γ 1 0))
    · exact absurd (Int.gcd_eq_zero_iff.mp h).2 h₁
    · exact h
  obtain ⟨p, r, hpr, hp, hr⟩ := Int.exists_gcd_one hgcd_pos
  set g : ℤ := (Int.gcd (γ 0 0 - 1) (γ 1 0) : ℤ) with hgdef
  have hgne : g ≠ 0 := by
    rw [hgdef]
    exact_mod_cast hgcd_pos.ne'
  refine ⟨p, r, Int.isCoprime_iff_gcd_eq_one.mpr hpr, ?_, ?_⟩
  ·
    have key : g * (γ 0 0 * p + γ 0 1 * r - p) = 0 := by
      linear_combination -(γ 0 0 - 1) * hp - γ 0 1 * hr + γ 0 0 * h₀ - hdet
    have h0 := (mul_eq_zero.mp key).resolve_left hgne
    linarith
  ·
    have key : g * (γ 1 0 * p + γ 1 1 * r - r) = 0 := by
      linear_combination -γ 1 0 * hp - (γ 1 1 - 1) * hr + γ 1 0 * h₀
    have h0 := (mul_eq_zero.mp key).resolve_left hgne
    linarith

private lemma exists_conj_T_zpow_of_trace_eq_two {γ : SL(2, ℤ)}
-- given
  (h₀ : (γ : ℤ ^ [2, 2]).trace = 2) :
-- imply
  ∃ (δ : SL(2, ℤ)) (n : ℤ), γ = δ * ModularGroup.T ^ n * δ⁻¹ := by
-- proof
  obtain hc | hc := eq_or_ne (γ 1 0) 0
  ·
    have hdet := det_entries γ
    rw [hc, mul_zero, sub_zero] at hdet
    rw [Matrix.trace_fin_two] at h₀
    have hsq : (γ 0 0 - 1) ^ 2 = 0 := by
      linear_combination γ 0 0 * h₀ - hdet
    have ha : γ 0 0 = 1 := by
      have := sq_eq_zero_iff.mp hsq
      linarith
    refine ⟨1, γ 0 1, ?_⟩
    rw [inv_one, mul_one, one_mul]
    exact eq_T_zpow_of_col ha hc
  ·
    obtain ⟨p, r, hpr, hfix1, hfix2⟩ := exists_isCoprime_fixed h₀ hc
    obtain ⟨δ, hδ00, hδ10⟩ := exists_col_eq hpr
    obtain ⟨hi00, hi01, hi10, hi11⟩ := inv_entries δ
    have hδdet := det_entries δ
    rw [hδ00, hδ10] at hδdet
    have hγδ0 : (γ * δ) 0 0 = δ 0 0 := by
      rwa [mul_entry γ δ 0 0, hδ00, hδ10]
    have hγδ1 : (γ * δ) 1 0 = δ 1 0 := by
      rwa [mul_entry γ δ 1 0, hδ00, hδ10]
    have hM00 : (δ⁻¹ * (γ * δ)) 0 0 = 1 := by
      rw [mul_entry δ⁻¹ (γ * δ) 0 0, hγδ0, hγδ1, hi00, hi01, hδ00, hδ10]
      linear_combination hδdet
    have hM10 : (δ⁻¹ * (γ * δ)) 1 0 = 0 := by
      rw [mul_entry δ⁻¹ (γ * δ) 1 0, hγδ0, hγδ1, hi10, hi11, hδ00, hδ10]
      ring
    refine ⟨δ, (δ⁻¹ * (γ * δ)) 0 1, ?_⟩
    rw [← eq_T_zpow_of_col hM00 hM10]
    group

private lemma classification {γ : SL(2, ℤ)}
-- given
  (h₀ : ((γ : ℤ ^ [2, 2]).trace) ^ 2 = 4) :
-- imply
  ∃ (ε δ : SL(2, ℤ)) (n : ℤ), (ε = 1 ∨ ε = -1) ∧ γ = ε * (δ * ModularGroup.T ^ n * δ⁻¹) := by
-- proof
  have hsplit : ((γ : ℤ ^ [2, 2]).trace - 2) * ((γ : ℤ ^ [2, 2]).trace + 2) = 0 := by
    linear_combination h₀
  obtain h | h := mul_eq_zero.mp hsplit
  ·
    obtain ⟨δ, n, hδ⟩ := exists_conj_T_zpow_of_trace_eq_two (γ := γ) (by linarith)
    exact ⟨1, δ, n, Or.inl rfl, by rwa [one_mul]⟩
  ·
    have htrneg : ((-γ : SL(2, ℤ)) : ℤ ^ [2, 2]).trace = 2 := by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg]
      linarith
    obtain ⟨δ, n, hδ⟩ := exists_conj_T_zpow_of_trace_eq_two htrneg
    refine ⟨-1, δ, n, Or.inr rfl, ?_⟩
    rw [neg_one_mul, ← hδ, neg_neg]

/--
[ModularGroup_exists_eq_conj_T_zpow_of_trace_sq_eq_four](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_ModularGroup_exists_eq_conj_T_zpow_of_trace_sq_eq_four.lean)
-/
@[path]
private lemma main
  {γ : SL(2, ℤ)}
-- given
  (h₀ : ((γ : ℤ ^ [2, 2]).trace) ^ 2 = 4) :
-- imply
  ∃ (ε δ : SL(2, ℤ)) (h : ℤ), (ε = 1 ∨ ε = -1) ∧ γ = ε * (δ * ModularGroup.T ^ h * δ⁻¹) :=
-- proof
  classification (γ := γ) h₀


-- created on 2026-10-23
-- updated on 2026-12-17
