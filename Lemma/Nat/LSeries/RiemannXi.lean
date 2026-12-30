module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.LSeries.RiemannXi
open RiemannXi
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[differentiable_riemannXi](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/RiemannXi.lean)
-/
@[path]
private lemma main
  :
-- imply
  Differentiable ℂ riemannXi := by
-- proof
  have h1 : Differentiable ℂ (fun s : ℂ => s * (s - 1) / 2) := by fun_prop
  have h2 := h1.mul differentiable_completedZeta₀
  have h3 := h2.add_const (1 / 2 : ℂ)
  unfold riemannXi
  exact h3


/--
[differentiable_riemannXi](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/RiemannXi.lean)
-/
public abbrev RiemannXi.differentiable_riemannXi := @_root_.main


/--
[riemannXi_one_sub](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/RiemannXi.lean)
-/
@[path]
private lemma riemannXi_one_sub_path
  (s : ℂ) :
-- imply
  riemannXi (1 - s) = riemannXi s := by
-- proof
  unfold riemannXi
  have hfactor : (1 - s) * ((1 - s) - 1) / 2 = s * (s - 1) / 2 := by ring
  rw [hfactor, completedRiemannZeta₀_one_sub]


/--
[riemannXi_one_sub](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/RiemannXi.lean)
-/
public abbrev RiemannXi.riemannXi_one_sub := @_root_.riemannXi_one_sub_path


/--
[riemannXi_eq_mul_completedRiemannZeta](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/RiemannXi.lean)
-/
@[path]
private lemma riemannXi_eq_mul_completedRiemannZeta_path
  {s : ℂ}
-- given
  (hs0 : s ≠ 0)
  (hs1 : s ≠ 1) :
-- imply
  riemannXi s = s * (s - 1) / 2 * completedRiemannZeta s := by
-- proof
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  unfold riemannXi
  rw [completedRiemannZeta_eq]
  field_simp
  ring


/--
[riemannXi_eq_mul_completedRiemannZeta](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/RiemannXi.lean)
-/
public abbrev RiemannXi.riemannXi_eq_mul_completedRiemannZeta := @_root_.riemannXi_eq_mul_completedRiemannZeta_path


/--
[riemannXi_ne_zero_of_one_le_re](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/RiemannXi.lean)
-/
@[path]
private lemma riemannXi_ne_zero_of_one_le_re_path
  {s : ℂ}
-- given
  (hs : 1 ≤ s.re) :
-- imply
  riemannXi s ≠ 0 := by
-- proof
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  obtain rfl | hs1 := eq_or_ne s 1
  · have hval : riemannXi 1 = 1 / 2 := by simp [riemannXi]
    rw [hval]
    norm_num
  · have hzeta := riemannZeta_ne_zero_of_one_le_re hs
    rw [riemannZeta_eq_completedRiemannZeta₀ hs0] at hzeta
    have hN : completedRiemannZeta₀ s - 1 / s - 1 / (1 - s) ≠ 0 :=
      fun hN => hzeta (by rw [hN, zero_div])
    have hfac : s * (s - 1) / 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) two_ne_zero
    have hag := riemannXi_eq_mul_completedRiemannZeta_path hs0 hs1
    rw [completedRiemannZeta_eq] at hag
    rw [hag]
    exact mul_ne_zero hfac hN


/--
[riemannXi_ne_zero_of_one_le_re](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/RiemannXi.lean)
-/
public abbrev RiemannXi.riemannXi_ne_zero_of_one_le_re := @_root_.riemannXi_ne_zero_of_one_le_re_path


/--
[re_pos_of_riemannXi_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/RiemannXi.lean)
-/
@[path]
private lemma re_pos_of_riemannXi_eq_zero_path
  {s : ℂ}
-- given
  (h : riemannXi s = 0) :
-- imply
  0 < s.re := by
-- proof
  by_contra hle
  push Not at hle
  have h1 : 1 ≤ (1 - s).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hne := riemannXi_ne_zero_of_one_le_re_path h1
  rw [riemannXi_one_sub_path] at hne
  exact hne h


/--
[re_pos_of_riemannXi_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/RiemannXi.lean)
-/
public abbrev RiemannXi.re_pos_of_riemannXi_eq_zero := @_root_.re_pos_of_riemannXi_eq_zero_path


/--
[re_lt_one_of_riemannXi_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/RiemannXi.lean)
-/
@[path]
private lemma re_lt_one_of_riemannXi_eq_zero_path
  {s : ℂ}
-- given
  (h : riemannXi s = 0) :
-- imply
  s.re < 1 := by
-- proof
  by_contra hle
  push Not at hle
  exact riemannXi_ne_zero_of_one_le_re_path hle h


/--
[re_lt_one_of_riemannXi_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/RiemannXi.lean)
-/
public abbrev RiemannXi.re_lt_one_of_riemannXi_eq_zero := @_root_.re_lt_one_of_riemannXi_eq_zero_path


/--
[riemannXi_mem_strip](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/RiemannXi.lean)
-/
@[path]
private lemma riemannXi_mem_strip_path
  {s : ℂ}
-- given
  (h : riemannXi s = 0) :
-- imply
  0 < s.re ∧ s.re < 1 :=
-- proof
  ⟨re_pos_of_riemannXi_eq_zero_path h, re_lt_one_of_riemannXi_eq_zero_path h⟩


/--
[riemannXi_mem_strip](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/RiemannXi.lean)
-/
public abbrev RiemannXi.riemannXi_mem_strip := @_root_.riemannXi_mem_strip_path


/--
[riemannXi_entire_functional_equation_and_critical_strip](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/RiemannXi.lean)
-/
@[path]
private lemma riemannXi_entire_functional_equation_and_critical_strip_path
  :
-- imply
  Differentiable ℂ riemannXi ∧
    (∀ s : ℂ, riemannXi (1 - s) = riemannXi s) ∧
    ∀ s : ℂ, riemannXi s = 0 → 0 < s.re ∧ s.re < 1 :=
-- proof
  ⟨main, riemannXi_one_sub_path,
    fun _s h => riemannXi_mem_strip_path h⟩


-- created on 2026-10-20
-- updated on 2026-12-30