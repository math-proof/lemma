module
public import Initialize.Tactic.Attr.Basic
public import Mathlib.NumberTheory.Padics.Hensel
open Polynomial PadicInt


public abbrev double_root_iff_derivative_root
  [CommRing R]
  {f : R[X]}
  {a : R} :
-- imply
  (f.eval a = 0 ∧ (derivative f).eval a = 0) ↔ (X - C a) ^ (2 : ℕ) ∣ f := by
-- proof
  constructor
  ·
    rintro ⟨hf, hf'⟩
    have h1 : (X - C a) ∣ f := dvd_iff_isRoot.mpr hf
    obtain ⟨q, hq⟩ := h1
    have hq_eval : q.eval a = 0 := by
      rw [← hf', hq, derivative_mul, eval_add, eval_mul, eval_mul,
        derivative_sub, derivative_X, derivative_C, sub_zero, eval_one,
        one_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
    have h2 : (X - C a) ∣ q := dvd_iff_isRoot.mpr hq_eval
    obtain ⟨r, hr⟩ := h2
    exact ⟨r, by rw [hq, hr]; ring⟩
  ·
    rintro ⟨g, hg⟩
    constructor
    ·
      rw [hg, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
        zero_pow (by norm_num : 2 ≠ 0), zero_mul]
    ·
      rw [hg, derivative_mul, derivative_pow]
      simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
        zero_pow (by norm_num : (2 : ℕ) - 1 ≠ 0), derivative_sub, derivative_X, derivative_C,
        sub_zero]
      ring

/--
[double_root_iff_derivative_root](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HenselsLemma.lean)
-/
@[path]
private lemma main
  [CommRing R]
  {f : R[X]}
  {a : R} :
-- imply
  (f.eval a = 0 ∧ (derivative f).eval a = 0) ↔ (X - C a) ^ (2 : ℕ) ∣ f :=
-- proof
  double_root_iff_derivative_root


public abbrev PadicInt.norm_eq_one_of_not_dvd
  {p : ℕ} [Fact p.Prime]
  {x : ℤ_[p]}
-- given
  (h : ¬ (↑p ∣ x)) :
-- imply
  ‖x‖ = 1 := by
-- proof
  rw [← PadicInt.isUnit_iff]
  by_contra h'
  exact h ((PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp h'))

/--
[PadicInt.norm_eq_one_of_not_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HenselsLemma.lean)
-/
@[path]
private lemma norm_eq_one_of_not_dvd_path
  {p : ℕ} [Fact p.Prime]
  {x : ℤ_[p]}
-- given
  (h : ¬ (↑p ∣ x)) :
-- imply
  ‖x‖ = 1 :=
-- proof
  PadicInt.norm_eq_one_of_not_dvd h


public abbrev hensel_lemma
  {p : ℕ} [Fact p.Prime]
  {f : Polynomial ℤ_[p]}
  {a : ℤ_[p]}
-- given
  (hfa : (↑p : ℤ_[p]) ∣ f.aeval a)
  (hda : ¬ (↑p : ℤ_[p]) ∣ f.derivative.aeval a) :
-- imply
  ∃! b : ℤ_[p], f.aeval b = 0 ∧ (↑p : ℤ_[p]) ∣ (b - a) := by
-- proof
  have hfa_norm : ‖f.aeval a‖ < 1 :=
    (PadicInt.norm_lt_one_iff_dvd _).mpr hfa
  have hda_norm : ‖f.derivative.aeval a‖ = 1 :=
    PadicInt.norm_eq_one_of_not_dvd hda
  have hnorm : ‖f.aeval a‖ <
    ‖f.derivative.aeval a‖ ^ 2 := by
    rw [hda_norm]; norm_num; exact hfa_norm
  obtain ⟨z, hz_root, hz_dist, _, hz_unique⟩ := hensels_lemma hnorm
  refine ⟨z, ⟨hz_root, ?_⟩, ?_⟩
  ·
    exact (PadicInt.norm_lt_one_iff_dvd _).mp (by rwa [hda_norm] at hz_dist)
  ·
    intro y ⟨hy_root, hy_dvd⟩
    apply hz_unique y hy_root
    rw [hda_norm]
    exact (PadicInt.norm_lt_one_iff_dvd _).mpr hy_dvd

/--
[hensel_lemma](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HenselsLemma.lean)
-/
@[path]
private lemma hensel_lemma_path
  {p : ℕ} [Fact p.Prime]
  {f : Polynomial ℤ_[p]}
  {a : ℤ_[p]}
-- given
  (hfa : (↑p : ℤ_[p]) ∣ f.aeval a)
  (hda : ¬ (↑p : ℤ_[p]) ∣ f.derivative.aeval a) :
-- imply
  ∃! b : ℤ_[p], f.aeval b = 0 ∧ (↑p : ℤ_[p]) ∣ (b - a) :=
-- proof
  hensel_lemma hfa hda


public abbrev hensel_lemma_norm
  {p : ℕ} [Fact p.Prime]
  {f : Polynomial ℤ_[p]}
  {a : ℤ_[p]}
-- given
  (hfa : ‖f.aeval a‖ < 1)
  (hda : ‖f.derivative.aeval a‖ = 1) :
-- imply
  ∃! b : ℤ_[p], f.aeval b = 0 ∧ ‖b - a‖ < (1 : ℝ) := by
-- proof
  have hnorm : ‖f.aeval a‖ <
    ‖f.derivative.aeval a‖ ^ 2 := by
    rw [hda]; norm_num; exact hfa
  obtain ⟨z, hz_root, hz_dist, _, hz_unique⟩ := hensels_lemma hnorm
  refine ⟨z, ⟨hz_root, by rwa [hda] at hz_dist⟩, ?_⟩
  intro y ⟨hy_root, hy_close⟩
  apply hz_unique y hy_root
  rwa [hda]

/--
[hensel_lemma_norm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HenselsLemma.lean)
-/
@[path]
private lemma hensel_lemma_norm_path
  {p : ℕ} [Fact p.Prime]
  {f : Polynomial ℤ_[p]}
  {a : ℤ_[p]}
-- given
  (hfa : ‖f.aeval a‖ < 1)
  (hda : ‖f.derivative.aeval a‖ = 1) :
-- imply
  ∃! b : ℤ_[p], f.aeval b = 0 ∧ ‖b - a‖ < (1 : ℝ) :=
-- proof
  hensel_lemma_norm hfa hda


-- created on 2026-10-23
-- updated on 2026-12-14
