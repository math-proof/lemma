module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.EllipticCurves.code.ModularCurves.Part3
open Manifold Def1811 Complex Metric Set Function
open scoped ContDiff
open Def1811
open scoped MatrixGroups
open ModularGroup
open ModularGroup UpperHalfPlane Complex Set Matrix SpecialLinearGroup
open Complex Metric Set Function
open scoped UpperHalfPlane
open Set
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[mem_principalCongruenceSubgroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma main
  {N : ℕ}
  {γ : SL(2, ℤ)} :
-- imply
  γ ∈ PrincipalCongruenceSubgroup N ↔ (γ 0 0 : ZMod N) = 1 ∧ (γ 0 1 : ZMod N) = 0 ∧ (γ 1 0 : ZMod N) = 0 ∧ (γ 1 1 : ZMod N) = 1 :=
-- proof
  CongruenceSubgroup.Gamma_mem


/--
[mem_principalCongruenceSubgroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev Def1811.mem_principalCongruenceSubgroup := @_root_.main


/--
[mem_congruenceSubgroup1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma mem_congruenceSubgroup1_path
  {N : ℕ}
  {A : SL(2, ℤ)} :
-- imply
  A ∈ CongruenceSubgroup1 N ↔ (A 0 0 : ZMod N) = 1 ∧ (A 1 1 : ZMod N) = 1 ∧ (A 1 0 : ZMod N) = 0 :=
-- proof
  CongruenceSubgroup.Gamma1_mem N A


/--
[mem_congruenceSubgroup1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev Def1811.mem_congruenceSubgroup1 := @_root_.mem_congruenceSubgroup1_path


/--
[principalCongruenceSubgroup_le_congruenceSubgroup1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma principalCongruenceSubgroup_le_congruenceSubgroup1_path
  {N : ℕ} :
-- imply
  PrincipalCongruenceSubgroup N ≤ CongruenceSubgroup1 N := by
-- proof
  intro γ hγ
  rw [main] at hγ
  rw [mem_congruenceSubgroup1_path]
  exact ⟨hγ.1, hγ.2.2.2, hγ.2.2.1⟩


/--
[principalCongruenceSubgroup_le_congruenceSubgroup1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev Def1811.principalCongruenceSubgroup_le_congruenceSubgroup1 := @_root_.principalCongruenceSubgroup_le_congruenceSubgroup1_path


/--
[congruenceSubgroup1_le_congruenceSubgroup0](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma congruenceSubgroup1_le_congruenceSubgroup0_path
  {N : ℕ} :
-- imply
  CongruenceSubgroup1 N ≤ CongruenceSubgroup0 N :=
-- proof
  CongruenceSubgroup.Gamma1_in_Gamma0 N


/--
[congruenceSubgroup1_le_congruenceSubgroup0](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev Def1811.congruenceSubgroup1_le_congruenceSubgroup0 := @_root_.congruenceSubgroup1_le_congruenceSubgroup0_path


/--
[isCongruenceSubgroup_principalCongruenceSubgroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma isCongruenceSubgroup_principalCongruenceSubgroup_path
  {N : ℕ}
  [NeZero N] :
-- imply
  IsCongruenceSubgroup (PrincipalCongruenceSubgroup N) :=
-- proof
  CongruenceSubgroup.Gamma_is_cong_sub N


/--
[isCongruenceSubgroup_principalCongruenceSubgroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev Def1811.isCongruenceSubgroup_principalCongruenceSubgroup := @_root_.isCongruenceSubgroup_principalCongruenceSubgroup_path


/--
[isCongruenceSubgroup_congruenceSubgroup1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma isCongruenceSubgroup_congruenceSubgroup1_path
  {N : ℕ}
  [NeZero N] :
-- imply
  IsCongruenceSubgroup (CongruenceSubgroup1 N) :=
-- proof
  CongruenceSubgroup.Gamma1_is_congruence N


/--
[isCongruenceSubgroup_congruenceSubgroup1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev Def1811.isCongruenceSubgroup_congruenceSubgroup1 := @_root_.isCongruenceSubgroup_congruenceSubgroup1_path


/--
[isCongruenceSubgroup_congruenceSubgroup0](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma isCongruenceSubgroup_congruenceSubgroup0_path
  {N : ℕ}
  [NeZero N] :
-- imply
  IsCongruenceSubgroup (CongruenceSubgroup0 N) :=
-- proof
  CongruenceSubgroup.Gamma0_is_congruence N


/--
[isCongruenceSubgroup_congruenceSubgroup0](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev Def1811.isCongruenceSubgroup_congruenceSubgroup0 := @_root_.isCongruenceSubgroup_congruenceSubgroup0_path


/--
[congruenceSubgroups_are_congruence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma congruenceSubgroups_are_congruence_path
  {N : ℕ}
  [NeZero N] :
-- imply
  Def1811.IsCongruenceSubgroup (PrincipalCongruenceSubgroup N) ∧ Def1811.IsCongruenceSubgroup (CongruenceSubgroup1 N) ∧ Def1811.IsCongruenceSubgroup (CongruenceSubgroup0 N) :=
-- proof
  ⟨isCongruenceSubgroup_principalCongruenceSubgroup_path N,
    isCongruenceSubgroup_congruenceSubgroup1_path N,
    isCongruenceSubgroup_congruenceSubgroup0_path N⟩
open Def1811
open scoped MatrixGroups


/--
[congruenceSubgroups_are_congruence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev congruenceSubgroups_are_congruence := @_root_.congruenceSubgroups_are_congruence_path

/--
[int_sq_bounded_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma int_sq_bounded_finite_path
  {N : ℝ} :
-- imply
  Set.Finite {n : ℤ | (n : ℝ) ^ 2 ≤ N} := by
-- proof
  by_cases hN : 0 ≤ N
  · apply Set.Finite.subset (Set.finite_Icc (-⌈√N⌉) ⌈√N⌉)
    intro n hn; simp only [Set.mem_ofPred_eq] at hn
    have : |(n : ℝ)| ≤ (⌈√N⌉ : ℝ) :=
      ((Real.sqrt_sq_eq_abs ↑n ▸ Real.sqrt_le_sqrt hn).trans (Int.le_ceil _))
    rw [Set.mem_Icc]
    exact ⟨by exact_mod_cast (show -(⌈√N⌉ : ℝ) ≤ (n : ℝ) by linarith [neg_abs_le (n : ℝ)]),
      by exact_mod_cast (show (n : ℝ) ≤ (⌈√N⌉ : ℝ) by linarith [le_abs_self (n : ℝ)])⟩
  · push Not at hN; convert Set.finite_empty; ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    linarith [sq_nonneg (n : ℝ)]


/--
[int_sq_bounded_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev int_sq_bounded_finite := @_root_.int_sq_bounded_finite_path

/--
[normSq_denom_eq_im_div](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma normSq_denom_eq_im_div_path
  {g : SL(2, ℤ)}
  {z : UpperHalfPlane} :
-- imply
  Complex.normSq (UpperHalfPlane.denom (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) g)) (z : ℂ)) = z.im / (g • z).im := by
-- proof
  have him := ModularGroup.im_smul_eq_div_normSq g z
  have hgz_pos : 0 < (g • z).im := (g • z).coe_im_pos
  have hns_pos : 0 < Complex.normSq (UpperHalfPlane.denom
    (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) g)) (z : ℂ)) := by
    rw [Complex.normSq_pos]; exact UpperHalfPlane.denom_ne_zero _ z
  rw [him]; field_simp


/--
[normSq_denom_eq_im_div](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev normSq_denom_eq_im_div := @_root_.normSq_denom_eq_im_div_path

/--
[normSq_denom_expand](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma normSq_denom_expand_path
  {g : SL(2, ℤ)}
  {z : UpperHalfPlane} :
-- imply
  Complex.normSq (UpperHalfPlane.denom (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) g)) (z : ℂ)) = (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * z.re + ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ))^2 + (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * z.im)^2 := by
-- proof
  rw [ModularGroup.denom_apply]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im]
  simp; ring


/--
[normSq_denom_expand](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev normSq_denom_expand := @_root_.normSq_denom_expand_path

/--
[lemma_18_1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma lemma_18_1_path
  {A B : Set UpperHalfPlane}
-- given
  (hA : IsCompact A)
  (hB : IsCompact B) :
-- imply
  Set.Finite {γ : SL(2, ℤ) | ∃ τ ∈ A, γ • τ ∈ B} := by
-- proof
  by_cases hAne : A.Nonempty
  · by_cases hBne : B.Nonempty
    ·
      obtain ⟨R_A, m_A, hm_A, hA_strip⟩ := UpperHalfPlane.subset_verticalStrip_of_isCompact hA
      obtain ⟨_, m_B, hm_B, hB_strip⟩ := UpperHalfPlane.subset_verticalStrip_of_isCompact hB
      obtain ⟨τ_max, hτ_max_mem, hτ_max⟩ :=
        hA.exists_isMaxOn hAne continuous_im.continuousOn
      set M_A := τ_max.im
      have hB_cpt : IsCompact (UpperHalfPlane.coe '' B) := hB.image continuous_coe
      obtain ⟨z_max, ⟨τ_z, hτ_z_mem, hτ_z_eq⟩, hz_max⟩ :=
        hB_cpt.exists_isMaxOn (hBne.image _) Complex.continuous_normSq.continuousOn
      set M_nsq_B := Complex.normSq z_max
      set r := M_A / m_B
      set N := max (max (r / m_A ^ 2) (2 * r + 2 * (r / m_A ^ 2) * R_A ^ 2))
        (max (M_nsq_B * r / m_A ^ 2)
          (2 * M_nsq_B * r + 2 * (M_nsq_B * r / m_A ^ 2) * R_A ^ 2))
      let entries : SL(2, ℤ) → ℤ × ℤ × ℤ × ℤ := fun γ =>
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0, (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1,
          (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1)
      have h_inj : Function.Injective entries := by
        intro γ₁ γ₂ h; simp only [entries, Prod.mk.injEq] at h; ext i j
        fin_cases i <;> fin_cases j <;>
          [exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2]
      set target : Set (ℤ × ℤ × ℤ × ℤ) := {abcd |
        (abcd.1 : ℝ)^2 ≤ N ∧ (abcd.2.1 : ℝ)^2 ≤ N ∧
        (abcd.2.2.1 : ℝ)^2 ≤ N ∧ (abcd.2.2.2 : ℝ)^2 ≤ N}
      have h_target_finite : target.Finite :=
        Set.Finite.subset
          ((int_sq_bounded_finite_path N).prod ((int_sq_bounded_finite_path N).prod
            ((int_sq_bounded_finite_path N).prod (int_sq_bounded_finite_path N))))
          (fun ⟨a, b, c, d⟩ ⟨ha, hb, hc, hd⟩ => ⟨ha, hb, hc, hd⟩)
      suffices h_sub : {γ : SL(2, ℤ) | ∃ τ ∈ A, γ • τ ∈ B} ⊆ entries ⁻¹' target by
        exact Set.Finite.subset (h_target_finite.preimage h_inj.injOn) h_sub
      intro γ ⟨τ, hτA, hgτB⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, target, entries]
      have hτ_strip := hA_strip hτA
      have hgτ_strip := hB_strip hgτB
      simp only [UpperHalfPlane.verticalStrip, Set.mem_ofPred_eq] at hτ_strip hgτ_strip
      have hτ_im_ge : m_A ≤ τ.im := hτ_strip.2
      have hτ_re_le : |τ.re| ≤ R_A := hτ_strip.1
      have hgτ_im_ge : m_B ≤ (γ • τ).im := hgτ_strip.2
      have hτ_im_le : τ.im ≤ M_A := hτ_max hτA
      have h_nsq_le : Complex.normSq (UpperHalfPlane.denom
        (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ))
        (τ : ℂ)) ≤ r := by
        rw [normSq_denom_eq_im_div_path]
        have h_gτ_im_pos : 0 < (γ • τ).im := (γ • τ).coe_im_pos
        rw [div_le_div_iff₀ h_gτ_im_pos hm_B]
        exact mul_le_mul_of_nonneg_right hτ_im_le (le_of_lt hm_B) |>.trans
          (mul_le_mul_of_nonneg_left hgτ_im_ge (le_of_lt τ_max.coe_im_pos))
      have h_expand := normSq_denom_expand_path γ τ
      set c_real := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ)
      set d_real := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ)
      set a_real := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ)
      set b_real := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ)
      have h_c_im_sq : (c_real * τ.im)^2 ≤ r := by
        calc (c_real * τ.im)^2
          ≤ (c_real * τ.re + d_real)^2 + (c_real * τ.im)^2 := le_add_of_nonneg_left (sq_nonneg _)
          _ = _ := h_expand.symm
          _ ≤ r := h_nsq_le
      have h_cd_re_sq : (c_real * τ.re + d_real)^2 ≤ r := by
        calc (c_real * τ.re + d_real)^2
          ≤ (c_real * τ.re + d_real)^2 + (c_real * τ.im)^2 := le_add_of_nonneg_right (sq_nonneg _)
          _ = _ := h_expand.symm
          _ ≤ r := h_nsq_le
      have h_c_sq : c_real^2 ≤ r / m_A^2 := by
        have h2 : c_real^2 * τ.im^2 ≤ r := by nlinarith
        have h3 : c_real^2 * m_A^2 ≤ c_real^2 * τ.im^2 :=
          mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hτ_im_ge) (sq_nonneg _)
        rw [le_div_iff₀ (by positivity : 0 < m_A^2)]; linarith
      have h_d_sq : d_real^2 ≤ 2 * r + 2 * (r / m_A^2) * R_A^2 := by
        have : d_real = (c_real * τ.re + d_real) - c_real * τ.re := by ring
        rw [this]
        calc ((c_real * τ.re + d_real) - c_real * τ.re)^2
          ≤ 2 * (c_real * τ.re + d_real)^2 + 2 * (c_real * τ.re)^2 := by
            have := sq_nonneg ((c_real * τ.re + d_real) + c_real * τ.re)
            nlinarith [sq_nonneg ((c_real * τ.re + d_real) - c_real * τ.re)]
          _ ≤ 2 * r + 2 * (c_real^2 * τ.re^2) := by nlinarith
          _ ≤ 2 * r + 2 * (r / m_A^2 * R_A^2) := by
            have : c_real^2 * τ.re^2 ≤ r / m_A^2 * R_A^2 := by
              apply mul_le_mul h_c_sq _ (sq_nonneg _) (by positivity)
              calc τ.re^2 ≤ |τ.re|^2 := le_of_eq (sq_abs _).symm
                _ ≤ R_A^2 := by nlinarith [abs_nonneg τ.re]
            linarith
          _ = 2 * r + 2 * (r / m_A ^ 2) * R_A ^ 2 := by ring
      have h_gτ_nsq_le : Complex.normSq (γ • τ : UpperHalfPlane) ≤ M_nsq_B := by
        exact hz_max (Set.mem_image_of_mem _ hgτB)
      have hdenom_ne' : (c_real : ℂ) * (τ : ℂ) + (d_real : ℂ) ≠ 0 := by
        have := UpperHalfPlane.denom_ne_zero
          (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ
        rw [ModularGroup.denom_apply] at this
        convert this using 1
      have h_num_denom : (a_real : ℂ) * (τ : ℂ) + (b_real : ℂ) =
        ((γ • τ : UpperHalfPlane) : ℂ) *
        ((c_real : ℂ) * (τ : ℂ) + (d_real : ℂ)) := by
        have hcoe := UpperHalfPlane.coe_specialLinearGroup_apply γ τ
        have : ((γ • τ : UpperHalfPlane) : ℂ) =
          ((a_real : ℂ) * (τ : ℂ) + (b_real : ℂ)) /
          ((c_real : ℂ) * (τ : ℂ) + (d_real : ℂ)) := by
          rw [hcoe]
          congr 1 <;> ring
        rw [this, div_mul_cancel₀ _ hdenom_ne']
      have h_nsq_num : Complex.normSq ((a_real : ℂ) * (τ : ℂ) + (b_real : ℂ)) ≤ M_nsq_B * r := by
        rw [h_num_denom, map_mul]
        apply mul_le_mul h_gτ_nsq_le _ (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
        exact h_nsq_le
      have h_num_expand : Complex.normSq ((a_real : ℂ) * (τ : ℂ) + (b_real : ℂ)) =
        (a_real * τ.re + b_real)^2 + (a_real * τ.im)^2 := by
        simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
          Complex.add_re, Complex.add_im]; ring
      have h_a_sq : a_real^2 ≤ M_nsq_B * r / m_A^2 := by
        have h1 : (a_real * τ.im)^2 ≤ M_nsq_B * r := by
          calc (a_real * τ.im)^2
            ≤ (a_real * τ.re + b_real)^2 + (a_real * τ.im)^2 := le_add_of_nonneg_left (sq_nonneg _)
            _ = _ := h_num_expand.symm
            _ ≤ M_nsq_B * r := h_nsq_num
        have h2 : a_real^2 * τ.im^2 ≤ M_nsq_B * r := by nlinarith
        have h3 : a_real^2 * m_A^2 ≤ a_real^2 * τ.im^2 :=
          mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hτ_im_ge) (sq_nonneg _)
        rw [le_div_iff₀ (by positivity : 0 < m_A^2)]; linarith
      have h_b_sq : b_real^2 ≤ 2 * M_nsq_B * r + 2 * (M_nsq_B * r / m_A^2) * R_A^2 := by
        have h_ab_re_sq : (a_real * τ.re + b_real)^2 ≤ M_nsq_B * r := by
          calc (a_real * τ.re + b_real)^2
            ≤ (a_real * τ.re + b_real)^2 + (a_real * τ.im)^2 := le_add_of_nonneg_right (sq_nonneg _)
            _ = _ := h_num_expand.symm
            _ ≤ M_nsq_B * r := h_nsq_num
        have : b_real = (a_real * τ.re + b_real) - a_real * τ.re := by ring
        rw [this]
        calc ((a_real * τ.re + b_real) - a_real * τ.re)^2
          ≤ 2 * (a_real * τ.re + b_real)^2 + 2 * (a_real * τ.re)^2 := by
            have := sq_nonneg ((a_real * τ.re + b_real) + a_real * τ.re)
            nlinarith [sq_nonneg ((a_real * τ.re + b_real) - a_real * τ.re)]
          _ ≤ 2 * (M_nsq_B * r) + 2 * (a_real^2 * τ.re^2) := by nlinarith
          _ ≤ 2 * (M_nsq_B * r) + 2 * (M_nsq_B * r / m_A^2 * R_A^2) := by
            have : a_real^2 * τ.re^2 ≤ M_nsq_B * r / m_A^2 * R_A^2 := by
              have hr_nn : 0 ≤ r := div_nonneg (le_of_lt τ_max.coe_im_pos) hm_B.le
              apply mul_le_mul h_a_sq _ (sq_nonneg _) (div_nonneg (mul_nonneg (Complex.normSq_nonneg _) hr_nn) (sq_nonneg _))
              calc τ.re^2 ≤ |τ.re|^2 := le_of_eq (sq_abs _).symm
                _ ≤ R_A^2 := by nlinarith [abs_nonneg τ.re]
            linarith
          _ = 2 * M_nsq_B * r + 2 * (M_nsq_B * r / m_A ^ 2) * R_A ^ 2 := by ring
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [a_real, b_real, c_real, d_real]
      ·
        calc (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ))^2
          = a_real^2 := rfl
          _ ≤ M_nsq_B * r / m_A^2 := h_a_sq
          _ ≤ N := le_max_of_le_right (le_max_left _ _)
      ·
        calc (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ))^2
          = b_real^2 := rfl
          _ ≤ 2 * M_nsq_B * r + 2 * (M_nsq_B * r / m_A^2) * R_A^2 := h_b_sq
          _ ≤ N := le_max_of_le_right (le_max_right _ _)
      ·
        calc (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ))^2
          = c_real^2 := rfl
          _ ≤ r / m_A^2 := h_c_sq
          _ ≤ N := le_max_of_le_left (le_max_left _ _)
      ·
        calc (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ))^2
          = d_real^2 := rfl
          _ ≤ 2 * r + 2 * (r / m_A^2) * R_A^2 := h_d_sq
          _ ≤ N := le_max_of_le_left (le_max_right _ _)
    ·
      convert Set.finite_empty; ext γ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro ⟨τ, _, hτB⟩; exact hBne ⟨γ • τ, hτB⟩
  ·
    convert Set.finite_empty; ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro ⟨τ, hτA, _⟩; exact hAne ⟨τ, hτA⟩
open Complex Metric Set Function


/--
[lemma_18_1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev lemma_18_1 := @_root_.lemma_18_1_path

/--
[iterate_mem_ball_of_mapsTo](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma iterate_mem_ball_of_mapsTo_path
  {R : ℝ}
  {f : ℂ → ℂ}
  {k : ℕ}
  {z : ℂ}
-- given
  (hf_maps : MapsTo f (ball (0 : ℂ) R) (ball (0 : ℂ) R))
  (hz : z ∈ ball (0 : ℂ) R) :
-- imply
  (f^[k]) z ∈ ball (0 : ℂ) R := by
-- proof
  induction k with
  | zero => exact hz
  | succ k ih => rw [iterate_succ', Function.comp_apply]; exact hf_maps ih


/--
[iterate_mem_ball_of_mapsTo](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev iterate_mem_ball_of_mapsTo := @_root_.iterate_mem_ball_of_mapsTo_path

/--
[iterate_eq_pow_mul_on_ball](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma iterate_eq_pow_mul_on_ball_path
  {ζ : ℂ}
  {R : ℝ}
  {f : ℂ → ℂ}
  {k : ℕ}
  {z : ℂ}
-- given
  (hf_maps : MapsTo f (ball (0 : ℂ) R) (ball (0 : ℂ) R))
  (hf_eq : ∀ z ∈ ball (0 : ℂ) R, f z = ζ * z)
  (hz : z ∈ ball (0 : ℂ) R) :
-- imply
  (f^[k]) z = ζ ^ k * z := by
-- proof
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ', Function.comp_apply,
      hf_eq _ (iterate_mem_ball_of_mapsTo_path hf_maps k hz), ih]
    ring


/--
[iterate_eq_pow_mul_on_ball](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev iterate_eq_pow_mul_on_ball := @_root_.iterate_eq_pow_mul_on_ball_path

/--
[disk_aut_fixing_origin_is_rotation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma disk_aut_fixing_origin_is_rotation_path
  {R : ℝ}
  {f g : ℂ → ℂ}
-- given
  (hR : 0 < R)
  (hf_diff : DifferentiableOn ℂ f (ball 0 R))
  (hf_maps : MapsTo f (ball 0 R) (ball 0 R))
  (hf_zero : f 0 = 0)
  (hg_diff : DifferentiableOn ℂ g (ball 0 R))
  (hg_maps : MapsTo g (ball 0 R) (ball 0 R))
  (hg_zero : g 0 = 0)
  (hgf : ∀ z ∈ ball (0 : ℂ) R, g (f z) = z) :
-- imply
  ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) R, f z = ζ * z := by
-- proof
  have hf_maps' : MapsTo f (ball 0 R) (closedBall 0 R) :=
    hf_maps.mono_right ball_subset_closedBall
  have hg_maps' : MapsTo g (ball 0 R) (closedBall 0 R) :=
    hg_maps.mono_right ball_subset_closedBall
  have hnorm_eq : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ = ‖z‖ := by
    intro z hz
    have hz' := mem_ball_zero_iff.mp hz
    have hfz' := mem_ball_zero_iff.mp (hf_maps hz)
    have h1 := Complex.norm_le_norm_of_mapsTo_ball hf_diff hf_maps' hf_zero hz'
    have h2 := Complex.norm_le_norm_of_mapsTo_ball hg_diff hg_maps' hg_zero hfz'
    rw [hgf z hz] at h2; linarith
  have ⟨z₀, hz₀, hz₀_ne⟩ : ∃ z₀ ∈ ball (0 : ℂ) R, z₀ ≠ 0 := by
    refine ⟨↑(R / 2), ?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : R / 2 > 0)]
      linarith
    · simp [hR.ne']
  have hdslope_eq : ‖dslope f 0 z₀‖ = R / R := by
    rw [div_self hR.ne', dslope_of_ne _ hz₀_ne, slope_def_module]
    simp only [hf_zero, sub_zero, norm_smul, norm_inv, hnorm_eq z₀ hz₀]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₀_ne)
  have hf_maps'' : MapsTo f (ball 0 R) (closedBall (f 0) R) := by rwa [hf_zero]
  obtain ⟨ζ, hζ_norm, hζ_eq⟩ :=
    Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hf_diff hf_maps''
      ⟨z₀, hz₀, hdslope_eq⟩
  rw [div_self hR.ne'] at hζ_norm
  refine ⟨ζ, hζ_norm, fun z hz => ?_⟩
  have := hζ_eq hz
  simp only [hf_zero, sub_zero, zero_add, smul_eq_mul] at this
  rw [this, mul_comm]


/--
[disk_aut_fixing_origin_is_rotation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev disk_aut_fixing_origin_is_rotation := @_root_.disk_aut_fixing_origin_is_rotation_path

/--
[disk_aut_primitive_root](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma disk_aut_primitive_root_path
  {R : ℝ}
  {f g : ℂ → ℂ}
  {n : ℕ}
-- given
  (hR : 0 < R)
  (hn : 0 < n)
  (hf_diff : DifferentiableOn ℂ f (ball 0 R))
  (hf_maps : MapsTo f (ball 0 R) (ball 0 R))
  (hf_zero : f 0 = 0)
  (hg_diff : DifferentiableOn ℂ g (ball 0 R))
  (hg_maps : MapsTo g (ball 0 R) (ball 0 R))
  (hg_zero : g 0 = 0)
  (hgf : ∀ z ∈ ball (0 : ℂ) R, g (f z) = z)
  (hiter : ∀ z ∈ ball (0 : ℂ) R, (f^[n]) z = z)
  (hmin : ∀ k : ℕ, 0 < k → k < n → ∃ z ∈ ball (0 : ℂ) R, (f^[k]) z ≠ z) :
-- imply
  ∃ ζ : ℂ, IsPrimitiveRoot ζ n ∧ ∀ z ∈ ball (0 : ℂ) R, f z = ζ * z := by
-- proof
  obtain ⟨ζ, _, hf_eq⟩ := disk_aut_fixing_origin_is_rotation_path hR hf_diff hf_maps hf_zero
    hg_diff hg_maps hg_zero hgf
  have ⟨z₀, hz₀, hz₀_ne⟩ : ∃ z₀ ∈ ball (0 : ℂ) R, z₀ ≠ 0 := by
    refine ⟨↑(R / 2), ?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : R / 2 > 0)]
      linarith
    · simp [hR.ne']
  have hζ_pow : ζ ^ n = 1 := by
    have h := hiter z₀ hz₀
    rw [iterate_eq_pow_mul_on_ball_path hf_maps hf_eq n hz₀] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h)).resolve_right hz₀_ne)
  exact ⟨ζ, ⟨hζ_pow, fun l hl => by
    by_contra h_ndvd
    have hmod_pos : 0 < l % n := by omega
    have hmod_lt : l % n < n := Nat.mod_lt l hn
    obtain ⟨w, hw, hw_ne⟩ := hmin (l % n) hmod_pos hmod_lt
    apply hw_ne
    rw [iterate_eq_pow_mul_on_ball_path hf_maps hf_eq (l % n) hw]
    have : ζ ^ (l % n) = 1 := by
      rw [← Nat.div_add_mod l n] at hl
      rwa [pow_add, pow_mul, hζ_pow, one_pow, one_mul] at hl
    rw [this, one_mul]⟩, hf_eq⟩
open scoped UpperHalfPlane


/--
[disk_aut_primitive_root](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev disk_aut_primitive_root := @_root_.disk_aut_primitive_root_path

/--
[lemma_18_8](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma lemma_18_8_path
  {τ_x : ℍ}
  {φ : ℍ → ℍ}
  {n : ℕ}
  {f g : ℂ → ℂ}
-- given
  (hn : 0 < n)
  (hφ_fix : φ τ_x = τ_x)
  (hφ_iter : ∀ τ : ℍ, (φ^[n]) τ = τ)
  (hφ_min : ∀ k : ℕ, 0 < k → k < n → ∃ τ : ℍ, (φ^[k]) τ ≠ τ)
  (hf_diff : DifferentiableOn ℂ f (ball 0 1))
  (hf_maps : MapsTo f (ball 0 1) (ball 0 1))
  (hf_zero : f 0 = 0)
  (hg_diff : DifferentiableOn ℂ g (ball 0 1))
  (hg_maps : MapsTo g (ball 0 1) (ball 0 1))
  (hg_zero : g 0 = 0)
  (hgf : ∀ z ∈ ball (0 : ℂ) 1, g (f z) = z)
  (hf_compat : ∀ τ : ℍ, f (deltaMap τ_x (τ : ℂ)) = deltaMap τ_x (φ τ : ℂ))
  (hδ_maps : ∀ τ : ℍ, deltaMap τ_x (τ : ℂ) ∈ ball (0 : ℂ) 1)
  (hf_iter : ∀ z ∈ ball (0 : ℂ) 1, (f^[n]) z = z)
  (hf_min : ∀ k : ℕ, 0 < k → k < n → ∃ z ∈ ball (0 : ℂ) 1, (f^[k]) z ≠ z) :
-- imply
  ∃ ζ : ℂ, IsPrimitiveRoot ζ n ∧ ∀ τ : ℍ, deltaMap τ_x (φ τ : ℂ) = ζ * deltaMap τ_x (τ : ℂ) := by
-- proof
  obtain ⟨ζ, hζ_prim, hf_eq⟩ := disk_aut_primitive_root_path one_pos hn
    hf_diff hf_maps hf_zero hg_diff hg_maps hg_zero hgf hf_iter hf_min
  exact ⟨ζ, hζ_prim, fun τ => by rw [← hf_compat τ]; exact hf_eq (deltaMap τ_x (τ : ℂ)) (hδ_maps τ)⟩
section Lemma182
open Set
open scoped MatrixGroups


/--
[lemma_18_8](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev lemma_18_8 := @_root_.lemma_18_8_path

/--
[sl2z_continuous_smul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma sl2z_continuous_smul_path
  {γ : SL(2, ℤ)} :
-- imply
  Continuous (fun z : UpperHalfPlane => γ • z) := by
-- proof
  change Continuous (fun z : UpperHalfPlane =>
    (Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) • z)
  exact continuous_const_smul _
set_option maxHeartbeats 1600000


/--
[sl2z_continuous_smul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev sl2z_continuous_smul := @_root_.sl2z_continuous_smul_path

/--
[lemma_18_2](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma lemma_18_2_path
  {τ₁ τ₂ : UpperHalfPlane} :
-- imply
  ∃ U₁ U₂ : Set UpperHalfPlane, IsOpen U₁ ∧ IsOpen U₂ ∧ τ₁ ∈ U₁ ∧ τ₂ ∈ U₂ ∧ ∀ γ : SL(2, ℤ), (∃ z ∈ U₁, γ • z ∈ U₂) ↔ γ • τ₁ = τ₂ := by
-- proof
  obtain ⟨K₁, hK₁_compact, hK₁_nhds⟩ := exists_compact_mem_nhds τ₁
  obtain ⟨K₂, hK₂_compact, hK₂_nhds⟩ := exists_compact_mem_nhds τ₂
  have hS_finite : Set.Finite {γ : SL(2, ℤ) | (∃ τ ∈ K₁, γ • τ ∈ K₂) ∧ γ • τ₁ ≠ τ₂} :=
    (lemma_18_1_path K₁ K₂ hK₁_compact hK₂_compact).subset (fun γ hγ => hγ.1)
  set S := hS_finite.toFinset
  have hsep : ∀ γ ∈ S, ∃ V W : Set UpperHalfPlane,
    IsOpen V ∧ IsOpen W ∧ γ • τ₁ ∈ V ∧ τ₂ ∈ W ∧ Disjoint V W := by
    intro γ hγ
    have := (Set.Finite.mem_toFinset hS_finite).mp hγ
    exact t2_separation this.2
  classical
  let V : SL(2, ℤ) → Set UpperHalfPlane := fun γ =>
    if h : γ ∈ S then (hsep γ h).choose else Set.univ
  let W : SL(2, ℤ) → Set UpperHalfPlane := fun γ =>
    if h : γ ∈ S then (hsep γ h).choose_spec.choose else Set.univ
  have hV : ∀ γ (h : γ ∈ S), IsOpen (V γ) ∧ γ • τ₁ ∈ V γ := by
    intro γ hγ; simp only [V, dite_eq_left hγ]
    exact ⟨(hsep γ hγ).choose_spec.choose_spec.1,
      (hsep γ hγ).choose_spec.choose_spec.2.2.1⟩
  have hW : ∀ γ (h : γ ∈ S), IsOpen (W γ) ∧ τ₂ ∈ W γ := by
    intro γ hγ; simp only [W, dite_eq_left hγ]
    exact ⟨(hsep γ hγ).choose_spec.choose_spec.2.1,
      (hsep γ hγ).choose_spec.choose_spec.2.2.2.1⟩
  have hVW_disj : ∀ γ (h : γ ∈ S), Disjoint (V γ) (W γ) := by
    intro γ hγ; simp only [V, W, dite_eq_left hγ]
    exact (hsep γ hγ).choose_spec.choose_spec.2.2.2.2
  let U₁ := interior K₁ ∩ ⋂ γ ∈ (S : Set SL(2, ℤ)), (fun z => γ • z) ⁻¹' V γ
  let U₂ := interior K₂ ∩ ⋂ γ ∈ (S : Set SL(2, ℤ)), W γ
  have hU₁_open : IsOpen U₁ := by
    apply IsOpen.inter isOpen_interior
    apply isOpen_biInter_finset
    intro γ hγ; exact (hV γ hγ).1.preimage (sl2z_continuous_smul_path γ)
  have hU₂_open : IsOpen U₂ := by
    apply IsOpen.inter isOpen_interior
    apply isOpen_biInter_finset
    intro γ hγ; exact (hW γ hγ).1
  have hτ₁_mem : τ₁ ∈ U₁ :=
    ⟨mem_interior_iff_mem_nhds.mpr hK₁_nhds, by
      simp only [mem_iInter]; intro γ hγ; exact mem_preimage.mpr (hV γ hγ).2⟩
  have hτ₂_mem : τ₂ ∈ U₂ :=
    ⟨mem_interior_iff_mem_nhds.mpr hK₂_nhds, by
      simp only [mem_iInter]; intro γ hγ; exact (hW γ hγ).2⟩
  refine ⟨U₁, U₂, hU₁_open, hU₂_open, hτ₁_mem, hτ₂_mem, fun γ => ?_⟩
  constructor
  ·
    rintro ⟨z, ⟨hz_K₁, hz_V⟩, hgz_K₂, hgz_W⟩
    by_cases hγ : γ ∈ S
    ·
      have hz_in_V : γ • z ∈ V γ := by
        simp only [mem_iInter] at hz_V; exact hz_V γ hγ
      have hgz_in_W : γ • z ∈ W γ := by
        simp only [mem_iInter] at hgz_W; exact hgz_W γ hγ
      exact absurd (Set.disjoint_iff.mp (hVW_disj γ hγ) ⟨hz_in_V, hgz_in_W⟩) id
    ·
      rw [Set.Finite.mem_toFinset] at hγ
      simp only [Set.mem_ofPred_eq] at hγ
      by_contra h
      exact hγ ⟨⟨z, interior_subset hz_K₁, interior_subset hgz_K₂⟩, h⟩
  ·
    intro heq
    exact ⟨τ₁, hτ₁_mem, heq ▸ hτ₂_mem⟩
end Lemma182
section Theorem189
open Manifold Def1811
open scoped MatrixGroups
/-- Axiom: the open cover `{U_x}` and atlas `{ψ_x}` of `X(1)` (from §18.3) give a
charted-space structure modelled on `ℂ`. -/
end Theorem189
section Theorem1810
open Manifold Def1811
open scoped MatrixGroups


/--
[lemma_18_2](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev lemma_18_2 := @_root_.lemma_18_2_path

/--
[X1.triangulation_V](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma triangulation_V_path
-- imply
  X1.triangulation.V = 3 :=
-- proof
  rfl


/--
[X1.triangulation_V](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev X1.triangulation_V := @_root_.triangulation_V_path

/--
[X1.triangulation_E](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma triangulation_E_path
-- imply
  X1.triangulation.E = 3 :=
-- proof
  rfl


/--
[X1.triangulation_E](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev X1.triangulation_E := @_root_.triangulation_E_path

/--
[X1.triangulation_F](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma triangulation_F_path
-- imply
  X1.triangulation.F = 2 :=
-- proof
  rfl


/--
[X1.triangulation_F](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev X1.triangulation_F := @_root_.triangulation_F_path

/--
[X1.genus_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma genus_eq_zero_path
-- imply
  X1.triangulation.g = 0 :=
-- proof
  rfl


/--
[X1.genus_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
public abbrev X1.genus_eq_zero := @_root_.genus_eq_zero_path

/--
[theorem_18_10](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularCurves.lean)
-/
@[path]
private lemma theorem_18_10_path
-- imply
  X1.triangulation.g = 0 :=
-- proof
  genus_eq_zero_path
/-- Strengthening of Theorem 18.10: `X(1)` is homeomorphic to the Riemann sphere
`ℂ ∪ {∞}` (which is the unique compact Riemann surface of genus 0). -/
end Theorem1810


-- created on 2026-10-23
-- updated on 2026-12-30