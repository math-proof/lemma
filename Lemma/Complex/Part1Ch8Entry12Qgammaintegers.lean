module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Analysis.SpecialFunctions.Part1Ch8Entry12Qgammaintegers
open MeasureTheory
open scoped Interval
open Ramanujan.Part1Ch8.Entry12Qgammaintegers hiding aux_denom chapter8UnitPow_eq_cpow aux_norm aux_kernel0 aux_kernel1 aux_kernel_ne aux_kernel_form aux_term aux_Fterm_eq aux_hasSum aux_zre aux_normF aux_bound_summable aux_bound_tsum aux_expand aux_intcpow aux_termintegral aux_memIoo aux_h01 aux_expansion_integrable aux_Fintegrable aux_hmeas aux_closedIntegrable aux_boundtsum_integrable aux_tsumF_integrable aux_kernel_intervalIntegrable ramanujan_part1_ch8_entry12_qgammaintegers_cpow ramanujan_part1_ch8_entry12_qgammaintegers
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[aux_denom](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma main (x : ℂ) (hx : 1 < x.re) (j : ℕ) :
  let k : ℂ := j + 1
  (k * x) ^ 3 - k * x ≠ 0 := by
  intro k
  have h1 : (1:ℝ) ≤ k.re := by
    have hj : (0:ℝ) ≤ ((j : ℂ)).re := by simp [Complex.natCast_re, Nat.cast_nonneg]
    have hkk : k.re = ((j : ℂ)).re + 1 := by simp [k, Complex.add_re]
    linarith
  have hzx : (1:ℝ) < (k * x).re := by
    have hkim : k.im = 0 := by
      simp [k, Complex.natCast_im]
    have hre : (k * x).re = k.re * x.re := by
      rw [Complex.mul_re, hkim]; simp
    rw [hre]
    nlinarith [hx, h1]
  have hfac : (k * x) ^ 3 - k * x = (k * x) * ((k * x) - 1) * ((k * x) + 1) := by ring
  rw [hfac]
  apply mul_ne_zero
  · apply mul_ne_zero
    · intro h
      have h2 : (k * x).re = 0 := by rw [h]; rfl
      linarith
    · intro h
      have h2 : ((k * x) - 1).re = 0 := by rw [h]; rfl
      rw [Complex.sub_re, Complex.one_re] at h2
      linarith
  · intro h
    have h2 : ((k * x) + 1).re = 0 := by rw [h]; rfl
    rw [Complex.add_re, Complex.one_re] at h2
    linarith


/--
[aux_denom](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_denom := @_root_.main


/--
[Part1Ch8Entry12Qgammaintegers](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma chapter8UnitPow_eq_cpow_path
-- given
  (x : ℂ)
  (u : ℝ)
  (hu : 0 < u) :
-- imply
  chapter8UnitPow x u = (u : ℂ) ^ x := by
-- proof
  have hune : u ≠ 0 := ne_of_gt hu
  have hcu : (u : ℂ) ≠ 0 := by exact_mod_cast hune
  unfold chapter8UnitPow
  simp only [hune, ↓reduceIte]
  rw [Complex.cpow_def_of_ne_zero hcu, Complex.ofReal_log hu.le]
  congr 1
  ring


/--
[Part1Ch8Entry12Qgammaintegers](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev chapter8UnitPow_eq_cpow := @_root_.chapter8UnitPow_eq_cpow_path


/--
[aux_norm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_norm_path (x : ℂ) (hx : 1 < x.re) (u : ℝ) (hu : u ∈ Set.Ioo 0 1) :
  ‖(u : ℂ) ^ x‖ < 1 := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
  have hxpos : (0:ℝ) < x.re := by linarith
  exact Real.rpow_lt_one hu0.le hu1 hxpos


/--
[aux_norm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_norm := @_root_.aux_norm_path


/--
[aux_kernel0](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_kernel0_path (x : ℂ) : chapter8Entry12Kernel x 0 = 0 := by
  unfold chapter8Entry12Kernel
  simp


/--
[aux_kernel0](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_kernel0 := @_root_.aux_kernel0_path


/--
[aux_kernel1](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_kernel1_path (x : ℂ) : chapter8Entry12Kernel x 1 = 0 := by
  unfold chapter8Entry12Kernel
  simp


/--
[aux_kernel1](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_kernel1 := @_root_.aux_kernel1_path


/--
[aux_kernel_ne](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_kernel_ne_path (x : ℂ) (hx : 1 < x.re) (u : ℝ) (hu : u ∈ Set.Ioo 0 1) :
  1 - (u : ℂ) ^ x ≠ 0 := by
  have hnorm := aux_norm_path x hx u hu
  intro h
  have hq : (u : ℂ) ^ x = 1 := (sub_eq_zero.mp h).symm
  rw [hq, norm_one] at hnorm
  exact lt_irrefl 1 hnorm


/--
[aux_kernel_ne](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_kernel_ne := @_root_.aux_kernel_ne_path


/--
[aux_kernel_form](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_kernel_form_path (x : ℂ) (u : ℝ) (hu : 0 < u) (hu1 : u ≠ 1) :
  chapter8Entry12Kernel x u =
    (u : ℂ) ^ (x - 2) * ((1 - u : ℝ) : ℂ) ^ 2 /
      (1 - (u : ℂ) ^ x) := by
  have hu0 : u ≠ 0 := ne_of_gt hu
  unfold chapter8Entry12Kernel
  rw [ite_eq_right hu0, ite_eq_right hu1, chapter8UnitPow_eq_cpow_path (x - 2) u hu,
    chapter8UnitPow_eq_cpow_path x u hu]


/--
[aux_kernel_form](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_kernel_form := @_root_.aux_kernel_form_path


/--
[aux_term](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_term_path (x : ℂ) (u : ℝ) (hu : 0 < u) (j : ℕ) :
  (u : ℂ) ^ (x - 2) * ((u : ℂ) ^ x) ^ j =
    (u : ℂ) ^ ((((j + 1 : ℕ)) : ℂ) * x - 2) := by
  have hcu : (u : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hu
  rw [← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ hcu]
  congr 1
  push_cast
  ring


/--
[aux_term](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_term := @_root_.aux_term_path


/--
[aux_Fterm_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_Fterm_eq_path (x : ℂ) (u : ℝ) (hu : 0 < u) (j : ℕ) :
  chapter8Fterm x j u =
    (u : ℂ) ^ (x - 2) * ((u : ℂ) ^ x) ^ j * (((1 - u : ℝ)) : ℂ) ^ 2 := by
  have ht := aux_term_path x u hu j
  unfold chapter8Fterm
  rw [← ht]


/--
[aux_Fterm_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_Fterm_eq := @_root_.aux_Fterm_eq_path


/--
[aux_hasSum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_hasSum_path (x : ℂ) (hx : 1 < x.re) (u : ℝ) (hu : u ∈ Set.Ioo 0 1) :
  HasSum (fun j => chapter8Fterm x j u) (chapter8Entry12Kernel x u) := by
  have hu0 : 0 < u := hu.1
  have hu1 : u < 1 := hu.2
  have hun1 : u ≠ 1 := ne_of_lt hu1
  have hnorm : ‖(u : ℂ) ^ x‖ < 1 := aux_norm_path x hx u hu
  have hgeom := hasSum_geometric_of_norm_lt_one hnorm
  have hker : chapter8Entry12Kernel x u =
    (u : ℂ) ^ (x - 2) * (((1 - u : ℝ)) : ℂ) ^ 2 * (1 - (u : ℂ) ^ x)⁻¹ := by
    rw [aux_kernel_form_path x u hu0 hun1, div_eq_mul_inv]
  have hmul := hgeom.mul_left ((u : ℂ) ^ (x - 2) * (((1 - u : ℝ)) : ℂ) ^ 2)
  rw [← hker] at hmul
  refine hmul.congr_fun (fun j => ?_)
  rw [aux_Fterm_eq_path x u hu0 j]
  ring


/--
[aux_hasSum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_hasSum := @_root_.aux_hasSum_path


/--
[aux_zre](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_zre_path (x : ℂ) (j : ℕ) :
  ((((j + 1 : ℕ)) : ℂ) * x - 2).re = (x.re - 2) + (j : ℝ) * x.re := by
  have h2 : (2:ℂ).re = (2:ℝ) := by simp
  rw [Complex.sub_re, Complex.mul_re, h2]
  simp only [Complex.natCast_re, Complex.natCast_im]
  push_cast
  ring


/--
[aux_zre](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_zre := @_root_.aux_zre_path


/--
[aux_normF](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_normF_path (x : ℂ) (hx : 1 < x.re) (u : ℝ) (hu : u ∈ Set.Ioo 0 1) (j : ℕ) :
  ‖chapter8Fterm x j u‖ ≤ chapter8Bound x j u := by
  have hu0 : 0 < u := hu.1
  have hu1 : u < 1 := hu.2
  have h1u : (0:ℝ) ≤ 1 - u := by linarith
  have hx1 : (1:ℝ) ≤ x.re := le_of_lt hx
  have hjnn : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
  have hnorm : ‖chapter8Fterm x j u‖ =
    u ^ ((((j + 1 : ℕ)) : ℂ) * x - 2).re * (1 - u) ^ 2 := by
    unfold chapter8Fterm
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    congr 1
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1u]
  rw [hnorm]
  unfold chapter8Bound
  have hle : u ^ ((((j + 1 : ℕ)) : ℂ) * x - 2).re ≤ u ^ (x.re - 2) * u ^ ((j : ℝ)) := by
    rw [aux_zre_path, Real.rpow_add hu0]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (le_of_lt hu0) _)
    apply Real.rpow_le_rpow_of_exponent_ge hu0 (le_of_lt hu1)
    calc (j:ℝ) = (j:ℝ) * 1 := by ring
      _ ≤ (j:ℝ) * x.re := mul_le_mul_of_nonneg_left hx1 hjnn
  calc u ^ ((((j + 1 : ℕ)) : ℂ) * x - 2).re * (1 - u) ^ 2
    ≤ (u ^ (x.re - 2) * u ^ ((j : ℝ))) * (1 - u) ^ 2 :=
      mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    _ = u ^ (x.re - 2) * u ^ ((j : ℝ)) * (1 - u) ^ 2 := by ring


/--
[aux_normF](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_normF := @_root_.aux_normF_path


/--
[aux_bound_summable](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_bound_summable_path (x : ℂ) (u : ℝ) (hu : u ∈ Set.Ioo 0 1) :
  Summable (fun j => chapter8Bound x j u) := by
  have hu0 : 0 < u := hu.1
  have hu1 : u < 1 := hu.2
  have hnorm : ‖(u : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hu0]; exact hu1
  have hgeom := summable_geometric_of_norm_lt_one hnorm
  have hfun : (fun j => chapter8Bound x j u) =
    (fun j => (u ^ (x.re - 2) * (1 - u) ^ 2) * u ^ (j:ℕ)) := by
    funext j
    unfold chapter8Bound
    simp only [Real.rpow_natCast]
    ring
  rw [hfun]
  exact hgeom.mul_left _


/--
[aux_bound_summable](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_bound_summable := @_root_.aux_bound_summable_path


/--
[aux_bound_tsum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_bound_tsum_path (x : ℂ) (u : ℝ) (hu : u ∈ Set.Ioo 0 1) :
  ∑' j, chapter8Bound x j u = u ^ (x.re - 2) * (1 - u) := by
  have hu0 : 0 < u := hu.1
  have hu1 : u < 1 := hu.2
  have hnorm : ‖(u : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hu0]; exact hu1
  have hgeom := tsum_geometric_of_norm_lt_one hnorm
  have hEq : ∀ j, chapter8Bound x j u = (u ^ (x.re - 2) * (1 - u) ^ 2) * u ^ (j:ℕ) := by
    intro j
    unfold chapter8Bound
    simp only [Real.rpow_natCast]
    ring
  rw [tsum_congr hEq, tsum_mul_left, hgeom]
  have hu1' : (1 : ℝ) - u ≠ 0 := by
    intro h; linarith
  field_simp


/--
[aux_bound_tsum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_bound_tsum := @_root_.aux_bound_tsum_path


/--
[aux_expand](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_expand_path (z : ℂ) (u : ℝ) (hu : u ≠ 0) :
  ((u : ℂ) ^ (z - 2)) * (((1 - u : ℝ)) : ℂ) ^ 2 =
    (u : ℂ) ^ (z - 2) - 2 * (u : ℂ) ^ (z - 1) + (u : ℂ) ^ z := by
  have hcu : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  have h1 : (((1 - u : ℝ)) : ℂ) = 1 - (u : ℂ) := by push_cast; ring
  rw [h1]
  have hsq : (1 - (u:ℂ)) ^ 2 = 1 - 2 * (u:ℂ) + (u:ℂ)^(2:ℕ) := by ring
  rw [hsq]
  have e1 : (u:ℂ)^(z-2) * (u:ℂ) = (u:ℂ)^(z-1) := by
    have h := (Complex.cpow_add (z-2) 1 hcu).symm
    rw [Complex.cpow_one] at h
    have heq : z - 2 + 1 = z - 1 := by ring
    rwa [heq] at h
  have e1' : (u:ℂ)^(z-2) * (2 * (u:ℂ)) = 2 * (u:ℂ)^(z-1) := by
    calc (u:ℂ)^(z-2) * (2 * (u:ℂ)) = 2 * ((u:ℂ)^(z-2) * (u:ℂ)) := by ring
      _ = 2 * (u:ℂ)^(z-1) := by rw [e1]
  have e2 : (u:ℂ)^(z-2) * (u:ℂ)^(2:ℕ) = (u:ℂ)^z := by
    have h := (Complex.cpow_add (z-2) 2 hcu).symm
    have heq : z - 2 + 2 = z := by ring
    rwa [heq, Complex.cpow_two] at h
  calc (u:ℂ)^(z-2) * (1 - 2 * (u:ℂ) + (u:ℂ)^(2:ℕ))
    = (u:ℂ)^(z-2) - (u:ℂ)^(z-2) * (2 * (u:ℂ)) + (u:ℂ)^(z-2) * (u:ℂ)^(2:ℕ) := by ring
    _ = (u:ℂ)^(z-2) - 2 * (u:ℂ)^(z-1) + (u:ℂ)^z := by rw [e1', e2]


/--
[aux_expand](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_expand := @_root_.aux_expand_path


/--
[aux_intcpow](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_intcpow_path (w : ℂ) (hw : -1 < w.re) :
  (∫ u in (0:ℝ)..1, ((u : ℂ) ^ w)) = 1 / (w + 1) := by
  rw [integral_cpow (Or.inl hw)]
  have h1 : ((1 : ℝ) : ℂ) ^ (w + 1) = 1 := by exact_mod_cast Complex.one_cpow (w+1)
  have h0 : ((0 : ℝ) : ℂ) ^ (w + 1) = 0 := by
    apply Complex.zero_cpow
    intro h
    have hre : (w + 1).re = 0 := by rw [h]; rfl
    rw [Complex.add_re, Complex.one_re] at hre
    linarith [hw]
  rw [h1, h0, sub_zero]


/--
[aux_intcpow](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_intcpow := @_root_.aux_intcpow_path


/--
[aux_termintegral](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_termintegral_path (x : ℂ) (hx : 1 < x.re) (j : ℕ) :
  (∫ u in (0:ℝ)..1, chapter8Fterm x j u) = chapter8PhiTerm x j := by
  set z : ℂ := (((j + 1 : ℕ)) : ℂ) * x with hz
  have hj1 : (1:ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
    have h : (0:ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    push_cast
    linarith
  have hzre : (1:ℝ) < z.re := by
    rw [hz, Complex.mul_re]
    simp only [Complex.natCast_im, Complex.natCast_re]
    nlinarith [hx, hj1]
  have h1 : -1 < (z - 2).re := by
    have hsub : (z - 2).re = z.re - 2 := by
      simp [Complex.sub_re]
    linarith
  have h2 : -1 < (z - 1).re := by
    have hsub : (z - 1).re = z.re - 1 := by
      rw [Complex.sub_re, Complex.one_re]
    linarith
  have h3 : -1 < z.re := by linarith
  have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ 0 := by
    rw [ae_iff]; simp
  have hae : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ι (0:ℝ) 1 →
    chapter8Fterm x j u =
      ((u:ℂ)^(z-2) - 2*(u:ℂ)^(z-1) + (u:ℂ)^z) := by
    filter_upwards [hne] with u hu _hmem
    unfold chapter8Fterm
    rw [hz]
    exact aux_expand_path _ _ hu
  rw [intervalIntegral.integral_congr_ae hae]
  have i1 : IntervalIntegrable (fun u : ℝ => (u:ℂ)^(z-2)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_cpow' h1
  have i2 : IntervalIntegrable (fun u : ℝ => (u:ℂ)^(z-1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_cpow' h2
  have i3 : IntervalIntegrable (fun u : ℝ => (u:ℂ)^z) volume 0 1 :=
    intervalIntegral.intervalIntegrable_cpow' h3
  have hint : IntervalIntegrable
    (fun u : ℝ => ((u:ℂ)^(z-2) - 2*(u:ℂ)^(z-1) + (u:ℂ)^z)) volume 0 1 := by
    apply IntervalIntegrable.add
    · apply IntervalIntegrable.sub
      · exact i1
      · exact i2.const_mul 2
    · exact i3
  rw [intervalIntegral.integral_add (IntervalIntegrable.sub i1 (i2.const_mul 2)) i3,
    intervalIntegral.integral_sub i1 (i2.const_mul 2)]
  rw [intervalIntegral.integral_const_mul, aux_intcpow_path _ h1, aux_intcpow_path _ h2,
    aux_intcpow_path _ h3]
  have e1 : z - 2 + 1 = z - 1 := by ring
  have e2 : z - 1 + 1 = z := by ring
  rw [e1, e2]
  have hz0 : z ≠ 0 := by
    intro h
    have hzz : z.re = 0 := by rw [h]; rfl
    linarith
  have hz1 : z - 1 ≠ 0 := by
    intro h
    have hzz : (z-1).re = 0 := by rw [h]; rfl
    rw [Complex.sub_re, Complex.one_re] at hzz; linarith
  have hz2 : z + 1 ≠ 0 := by
    intro h
    have hzz : (z+1).re = 0 := by rw [h]; rfl
    rw [Complex.add_re, Complex.one_re] at hzz; linarith
  have hid : 1 / (z - 1) - 2 * (1 / z) + 1 / (z + 1) = 2 / (z ^ 3 - z) := by
    have hfac : z ^ 3 - z = z * (z - 1) * (z + 1) := by ring
    rw [hfac]; field_simp; ring
  rw [hid]
  unfold chapter8PhiTerm
  simp only [hz]


/--
[aux_termintegral](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_termintegral := @_root_.aux_termintegral_path


/--
[aux_memIoo](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_memIoo_path (u : ℝ) (huI : u ∈ Ι (0 : ℝ) 1) (hu1 : u ≠ 1) :
  u ∈ Set.Ioo 0 1 := by
  rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at huI
  exact ⟨huI.1, lt_of_le_of_ne huI.2 hu1⟩


/--
[aux_memIoo](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_memIoo := @_root_.aux_memIoo_path


/--
[aux_h01](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_h01_path : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ 0 ∧ u ≠ 1 := by
  have h0 : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ 0 := by
    rw [ae_iff]; simp
  have h1 : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ 1 := by
    rw [ae_iff]; simp
  filter_upwards [h0, h1] with u hu0 hu1 using ⟨hu0, hu1⟩


/--
[aux_h01](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_h01 := @_root_.aux_h01_path


/--
[aux_expansion_integrable](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_expansion_integrable_path (x : ℂ) (hx : 1 < x.re) (j : ℕ) :
  IntervalIntegrable
    (fun u : ℝ => ((u:ℂ)^((((j+1:ℕ)):ℂ) * x - 2) - 2*(u:ℂ)^((((j+1:ℕ)):ℂ) * x - 1)
      + (u:ℂ)^((((j+1:ℕ)):ℂ) * x)))
    volume 0 1 := by
  have hj1 : (1:ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
    have h : (0:ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    push_cast
    linarith
  have hzre : (1:ℝ) < (((((j + 1 : ℕ)) : ℂ) * x)).re := by
    rw [Complex.mul_re]
    simp only [Complex.natCast_im, Complex.natCast_re]
    nlinarith [hx, hj1]
  have hsub2 : ∀ w : ℂ, (w - 2).re = w.re - 2 := by
    intro w
    have h2 : (2:ℂ).re = (2:ℝ) := by simp
    rw [Complex.sub_re, h2]
  have hsub1 : ∀ w : ℂ, (w - 1).re = w.re - 1 := by
    intro w
    rw [Complex.sub_re, Complex.one_re]
  have h1 : -1 < (((((j + 1 : ℕ)) : ℂ) * x - 2)).re := by
    rw [hsub2]; linarith
  have h2 : -1 < (((((j + 1 : ℕ)) : ℂ) * x - 1)).re := by
    rw [hsub1]; linarith
  have h3 : -1 < (((((j + 1 : ℕ)) : ℂ) * x)).re := by linarith
  exact ((intervalIntegral.intervalIntegrable_cpow' h1).sub
    ((intervalIntegral.intervalIntegrable_cpow' h2).const_mul 2)).add
    (intervalIntegral.intervalIntegrable_cpow' h3)


/--
[aux_expansion_integrable](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_expansion_integrable := @_root_.aux_expansion_integrable_path


/--
[aux_Fintegrable](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_Fintegrable_path (x : ℂ) (hx : 1 < x.re) (j : ℕ) :
  IntervalIntegrable (chapter8Fterm x j) volume 0 1 := by
  apply IntervalIntegrable.congr_ae (aux_expansion_integrable_path x hx j)
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  filter_upwards [aux_h01_path] with u ⟨hu0, _⟩
  intro _
  unfold chapter8Fterm
  exact (aux_expand_path _ _ hu0).symm


/--
[aux_Fintegrable](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_Fintegrable := @_root_.aux_Fintegrable_path


/--
[aux_hmeas](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_hmeas_path (x : ℂ) (hx : 1 < x.re) (j : ℕ) :
  AEStronglyMeasurable (chapter8Fterm x j) (volume.restrict (Ι (0:ℝ) 1)) :=
  Integrable.aestronglyMeasurable (intervalIntegrable_iff.mp (aux_Fintegrable_path x hx j))


/--
[aux_hmeas](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_hmeas := @_root_.aux_hmeas_path


/--
[aux_closedIntegrable](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_closedIntegrable_path (x : ℂ) (hx : 1 < x.re) :
  IntervalIntegrable (fun u : ℝ => u ^ (x.re - 2) * (1 - u)) volume 0 1 := by
  have hbase : IntervalIntegrable (fun u : ℝ => u ^ (x.re - 2)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1:ℝ) < x.re - 2)
  have hcont : ContinuousOn (fun u : ℝ => 1 - u) ([[0, 1]] : Set ℝ) :=
    (continuous_const.sub continuous_id).continuousOn
  exact hbase.mul_continuousOn hcont


/--
[aux_closedIntegrable](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_closedIntegrable := @_root_.aux_closedIntegrable_path


/--
[aux_boundtsum_integrable](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_boundtsum_integrable_path (x : ℂ) (hx : 1 < x.re) :
  IntervalIntegrable (fun u => ∑' j, chapter8Bound x j u) volume 0 1 := by
  apply IntervalIntegrable.congr_ae (aux_closedIntegrable_path x hx)
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  filter_upwards [aux_h01_path] with u ⟨hu0, hu1⟩
  intro huI
  exact (aux_bound_tsum_path x u (aux_memIoo_path u huI hu1)).symm


/--
[aux_boundtsum_integrable](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_boundtsum_integrable := @_root_.aux_boundtsum_integrable_path


/--
[aux_tsumF_integrable](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_tsumF_integrable_path (x : ℂ) (hx : 1 < x.re) :
  Integrable (fun u => ∑' j, chapter8Fterm x j u) (volume.restrict (Ι (0:ℝ) 1)) := by
  apply Integrable.mono' (intervalIntegrable_iff.mp (aux_boundtsum_integrable_path x hx))
  · exact AEStronglyMeasurable.tsum (fun j => aux_hmeas_path x hx j)
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [aux_h01_path] with u ⟨hu0, hu1⟩
    intro huI
    have hu := aux_memIoo_path u huI hu1
    have hnorms : Summable (fun j => ‖chapter8Fterm x j u‖) :=
      Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => aux_normF_path x hx u hu j)
        (aux_bound_summable_path x u hu)
    calc ‖∑' j, chapter8Fterm x j u‖ ≤ ∑' j, ‖chapter8Fterm x j u‖ :=
      norm_tsum_le_tsum_norm hnorms
      _ ≤ ∑' j, chapter8Bound x j u :=
        Summable.tsum_le_tsum (fun j => aux_normF_path x hx u hu j) hnorms
          (aux_bound_summable_path x u hu)


/--
[aux_tsumF_integrable](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_tsumF_integrable := @_root_.aux_tsumF_integrable_path


/--
[aux_kernel_intervalIntegrable](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma aux_kernel_intervalIntegrable_path (x : ℂ) (hx : 1 < x.re) :
  IntervalIntegrable (chapter8Entry12Kernel x) volume 0 1 := by
  have hInt : IntervalIntegrable (fun u => ∑' j, chapter8Fterm x j u) volume 0 1 := by
    rw [intervalIntegrable_iff]
    exact aux_tsumF_integrable_path x hx
  apply IntervalIntegrable.congr_ae hInt
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  refine Filter.Eventually.of_forall (fun u huI => ?_)
  rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at huI
  by_cases hu1 : u = 1
  · subst hu1
    have h0 : ∀ j, chapter8Fterm x j (1:ℝ) = 0 := by
      intro j
      unfold chapter8Fterm
      push_cast
      simp
    change ∑' j, chapter8Fterm x j (1:ℝ) = chapter8Entry12Kernel x 1
    rw [tsum_congr h0, tsum_zero, aux_kernel1_path x]
  · have hu : u ∈ Set.Ioo 0 1 := ⟨huI.1, lt_of_le_of_ne huI.2 hu1⟩
    exact HasSum.tsum_eq (aux_hasSum_path x hx u hu)


/--
[aux_kernel_intervalIntegrable](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev aux_kernel_intervalIntegrable := @_root_.aux_kernel_intervalIntegrable_path


/--
[Part1Ch8Entry12Qgammaintegers](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma ramanujan_part1_ch8_entry12_qgammaintegers_cpow_path
-- given
  (x : ℂ)
  (hx : 1 < x.re) :
-- imply
  (∀ j : ℕ,
    (((j : ℂ) + 1) * x) ^ 3 - ((j : ℂ) + 1) * x ≠ 0) ∧
    Summable (chapter8PhiTerm x) ∧
    chapter8Entry12Kernel x 0 = 0 ∧
    chapter8Entry12Kernel x 1 = 0 ∧
    (∀ u : ℝ,
      u ∈ Set.Ioo 0 1 →
        1 - (u : ℂ) ^ x ≠ 0 ∧
          chapter8Entry12Kernel x u =
            (u : ℂ) ^ (x - 2) * ((1 - u : ℝ) : ℂ) ^ 2 /
              (1 - (u : ℂ) ^ x)) ∧
    IntervalIntegrable (chapter8Entry12Kernel x) volume 0 1 ∧
    (∫ u in (0 : ℝ)..1, chapter8Entry12Kernel x u) =
      chapter8Phi x - 1 := by
-- proof
  have hmain : HasSum (fun j => ∫ u in (0:ℝ)..1, chapter8Fterm x j u)
    (∫ u in (0:ℝ)..1, chapter8Entry12Kernel x u) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun j u => chapter8Bound x j u) ?_ ?_ ?_ ?_ ?_
    · intro j
      exact aux_hmeas_path x hx j
    · intro j
      filter_upwards [aux_h01_path] with u ⟨hu0, hu1⟩
      intro huI
      exact aux_normF_path x hx u (aux_memIoo_path u huI hu1) j
    · filter_upwards [aux_h01_path] with u ⟨hu0, hu1⟩
      intro huI
      exact aux_bound_summable_path x u (aux_memIoo_path u huI hu1)
    · exact aux_boundtsum_integrable_path x hx
    · filter_upwards [aux_h01_path] with u ⟨hu0, hu1⟩
      intro huI
      exact aux_hasSum_path x hx u (aux_memIoo_path u huI hu1)
  have hmain2 : HasSum (chapter8PhiTerm x)
    (∫ u in (0:ℝ)..1, chapter8Entry12Kernel x u) := by
    have heq : (fun j => ∫ u in (0:ℝ)..1, chapter8Fterm x j u) = chapter8PhiTerm x := by
      funext j
      exact aux_termintegral_path x hx j
    rwa [heq] at hmain
  refine ⟨fun j => main x hx j, hmain2.summable, aux_kernel0_path x, aux_kernel1_path x, ?_,
    aux_kernel_intervalIntegrable_path x hx, ?_⟩
  · intro u hu
    exact ⟨aux_kernel_ne_path x hx u hu,
      aux_kernel_form_path x u hu.1 (ne_of_lt hu.2)⟩
  · have htsum := HasSum.tsum_eq hmain2
    unfold chapter8Phi
    rw [htsum]
    ring


/--
[Part1Ch8Entry12Qgammaintegers](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
public abbrev ramanujan_part1_ch8_entry12_qgammaintegers_cpow := @_root_.ramanujan_part1_ch8_entry12_qgammaintegers_cpow_path


/--
[Part1Ch8Entry12Qgammaintegers](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch8Entry12Qgammaintegers.lean)
-/
@[path]
private lemma ramanujan_part1_ch8_entry12_qgammaintegers_path
-- given
  (x : ℂ)
  (hx : 1 < x.re) :
-- imply
  (∀ j : ℕ,
    (((j : ℂ) + 1) * x) ^ 3 - ((j : ℂ) + 1) * x ≠ 0) ∧
    Summable (chapter8PhiTerm x) ∧
    chapter8Entry12Kernel x 0 = 0 ∧
    chapter8Entry12Kernel x 1 = 0 ∧
    (∀ u : ℝ,
      u ∈ Set.Ioo 0 1 →
        1 - chapter8UnitPow x u ≠ 0 ∧
          chapter8Entry12Kernel x u =
            chapter8UnitPow (x - 2) u * ((1 - u : ℝ) : ℂ) ^ 2 /
              (1 - chapter8UnitPow x u)) ∧
    IntervalIntegrable (chapter8Entry12Kernel x) volume 0 1 ∧
    (∫ u in (0 : ℝ)..1, chapter8Entry12Kernel x u) =
      chapter8Phi x - 1 := by
-- proof
  obtain ⟨hdenom, hsum, hk0, hk1, hker, hint, hval⟩ :=
    ramanujan_part1_ch8_entry12_qgammaintegers_cpow_path x hx
  refine ⟨hdenom, hsum, hk0, hk1, ?_, hint, hval⟩
  intro u hu
  obtain ⟨hne, hform⟩ := hker u hu
  rw [← chapter8UnitPow_eq_cpow_path x u hu.1] at hne
  rw [← chapter8UnitPow_eq_cpow_path x u hu.1, ← chapter8UnitPow_eq_cpow_path (x - 2) u hu.1] at hform
  exact ⟨hne, hform⟩


-- created on 2026-10-10
-- updated on 2026-12-30