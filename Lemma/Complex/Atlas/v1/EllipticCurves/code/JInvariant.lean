module
import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.EllipticCurves.code.JInvariant


open Polynomial


/--
[shortWeierstrassCurve_c₄_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma shortWeierstrassCurve_c₄_aux
  [Field k]
(A B : k) :
-- imply
  (shortWeierstrassCurve A B).c₄ = -48 * A := by
-- proof
  simp only [shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄]
  ring

/--
[main](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
@[path, simp]
private lemma main
  [Field k]
(A B : k) :
-- imply
  (shortWeierstrassCurve A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
-- proof
  simp only [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/--
[four_ne_zero_of_two_ne_zero_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma four_ne_zero_of_two_ne_zero_aux
  [Field k]
-- given
-- given
  (h2 : (2 : k) ≠ 0) :
-- imply
  -- imply
  (4 : k) ≠ 0 := by
-- proof
-- proof
  have : (4 : k) = 2 ^ 2 := by norm_num
  rw [this]; exact pow_ne_zero 2 h2

/--
[sixteen_ne_zero_of_two_ne_zero_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma sixteen_ne_zero_of_two_ne_zero_aux
  [Field k]
-- given
-- given
  (h2 : (2 : k) ≠ 0) :
-- imply
  -- imply
  (16 : k) ≠ 0 := by
-- proof
-- proof
  have : (16 : k) = 2 ^ 4 := by norm_num
  rw [this]; exact pow_ne_zero 4 h2

/--
[shortWeierstrassCurve_isElliptic_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma shortWeierstrassCurve_isElliptic_aux
  [Field k]
  {A B : k}
-- given
-- given
  (h2 : (2 : k) ≠ 0)
  (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
-- imply
  -- imply
  (shortWeierstrassCurve A B).IsElliptic := by
-- proof
-- proof
  constructor
  rw [isUnit_iff_ne_zero, main]
  exact mul_ne_zero (neg_ne_zero.mpr (sixteen_ne_zero_of_two_ne_zero_aux h2)) hΔ

/--
[j_eq_jInvariant_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma j_eq_jInvariant_aux
  [Field k]
  {A B : k}
-- given
-- given
  (h2 : (2 : k) ≠ 0)
  (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
-- imply
  -- imply
  letI : (shortWeierstrassCurve A B).IsElliptic :=
    shortWeierstrassCurve_isElliptic_aux (A := A) (B := B) h2 hΔ
  (shortWeierstrassCurve A B).j = jInvariant A B := by
-- proof
-- proof
  have : (shortWeierstrassCurve A B).IsElliptic :=
    shortWeierstrassCurve_isElliptic_aux (A := A) (B := B) h2 hΔ
  rw [WeierstrassCurve.j_eq, jInvariant, main, shortWeierstrassCurve_c₄_aux]
  have h16 : (16 : k) ≠ 0 := sixteen_ne_zero_of_two_ne_zero_aux h2
  field_simp
  ring

/--
[jInvariant_of_A_eq_zero_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma jInvariant_of_A_eq_zero_aux
  [Field k]
  {B : k} :
-- imply
  -- imply
  jInvariant (0 : k) B = 0 := by
-- proof
-- proof
  simp [jInvariant]

/--
[jInvariant_of_B_eq_zero_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma jInvariant_of_B_eq_zero_aux
  [Field k]
  {A : k}
-- given
-- given
  (hA : A ≠ 0)
  (h2 : (2 : k) ≠ 0) :
-- imply
  -- imply
  jInvariant A (0 : k) = 1728 := by
-- proof
-- proof
  simp only [jInvariant, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    add_zero]
  rw [mul_div_cancel_right₀]
  exact mul_ne_zero (four_ne_zero_of_two_ne_zero_aux h2) (pow_ne_zero 3 hA)

/--
[twentyseven_ne_zero_of_three_ne_zero_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma twentyseven_ne_zero_of_three_ne_zero_aux
  [Field k]
-- given
-- given
  (h3 : (3 : k) ≠ 0) :
-- imply
  -- imply
  (27 : k) ≠ 0 := by
-- proof
-- proof
  have : (27 : k) = 3 ^ 3 := by norm_num
  rw [this]; exact pow_ne_zero 3 h3

/--
[onehundredeight_ne_zero_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma onehundredeight_ne_zero_aux
  [Field k]
-- given
-- given
  (h2 : (2 : k) ≠ 0)
  (h3 : (3 : k) ≠ 0) :
-- imply
  -- imply
  (108 : k) ≠ 0 := by
-- proof
-- proof
  have : (108 : k) = 2 ^ 2 * 3 ^ 3 := by norm_num
  rw [this]; exact mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 3 h3)

/--
[seventeentwentyeight_ne_zero_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma seventeentwentyeight_ne_zero_aux
  [Field k]
-- given
-- given
  (h2 : (2 : k) ≠ 0)
  (h3 : (3 : k) ≠ 0) :
-- imply
  -- imply
  (1728 : k) ≠ 0 := by
-- proof
-- proof
  have : (1728 : k) = 2 ^ 6 * 3 ^ 3 := by norm_num
  rw [this]; exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)

/--
[jInvariant_surjective_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma jInvariant_surjective_aux
  [Field k]
  {j₀ : k}
-- given
-- given
  (h2 : (2 : k) ≠ 0)
  (h3 : (3 : k) ≠ 0) :
-- imply
  -- imply
  ∃ A B : k, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧ jInvariant A B = j₀ := by
-- proof
-- proof
  by_cases hj0 : j₀ = 0
  ·
    refine ⟨0, 1, ?_, ?_⟩
    · simp only [mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add,
      one_pow, mul_one]
      exact twentyseven_ne_zero_of_three_ne_zero_aux h3
    · rw [hj0]; simp [jInvariant]
  · by_cases hj1728 : j₀ = 1728
    ·
      refine ⟨1, 0, ?_, ?_⟩
      · simp only [one_pow, mul_one, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, add_zero]
        exact four_ne_zero_of_two_ne_zero_aux h2
      · rw [hj1728]; unfold jInvariant
        simp only [one_pow, mul_one, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, mul_zero, add_zero]
        have h4 : (4 : k) ≠ 0 := four_ne_zero_of_two_ne_zero_aux h2
        field_simp
    ·
      have h1728' : (1728 : k) - j₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hj1728)
      have hdisc : 4 * (3 * j₀ * (1728 - j₀)) ^ 3 +
        27 * (2 * j₀ * (1728 - j₀) ^ 2) ^ 2 ≠ 0 := by
        rw [show 4 * (3 * j₀ * (1728 - j₀)) ^ 3 + 27 * (2 * j₀ * (1728 - j₀) ^ 2) ^ 2
          = 108 * 1728 * j₀ ^ 2 * (1728 - j₀) ^ 3 from by ring]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (onehundredeight_ne_zero_aux h2 h3)
          (seventeentwentyeight_ne_zero_aux h2 h3)) (pow_ne_zero 2 hj0)) (pow_ne_zero 3 h1728')
      refine ⟨3 * j₀ * (1728 - j₀), 2 * j₀ * (1728 - j₀) ^ 2, hdisc, ?_⟩
      unfold jInvariant
      rw [div_eq_iff hdisc]
      ring

/--
[short_weierstrass_iso_forward_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma short_weierstrass_iso_forward_aux
  [Field k]
  {A B A' B' : k}
  {C : WeierstrassCurve.VariableChange k}
-- given
-- given
  (h2 : (2 : k) ≠ 0)
  (h3 : (3 : k) ≠ 0)
  (hC : C • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve k) = ⟨0, 0, 0, A', B'⟩) :
-- imply
  -- imply
  C.s = 0 ∧ C.r = 0 ∧ C.t = 0 ∧ A' = (↑C.u⁻¹ : k) ^ 4 * A ∧ B' = (↑C.u⁻¹ : k) ^ 6 * B := by
-- proof
-- proof
  have ha₁ := congr_arg WeierstrassCurve.a₁ hC
  have ha₂ := congr_arg WeierstrassCurve.a₂ hC
  have ha₃ := congr_arg WeierstrassCurve.a₃ hC
  have ha₄ := congr_arg WeierstrassCurve.a₄ hC
  have ha₆ := congr_arg WeierstrassCurve.a₆ hC
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆,
    zero_add, mul_zero, sub_zero, add_zero] at ha₁ ha₂ ha₃ ha₄ ha₆
  have hs : C.s = 0 := by
    have h1 : 2 * C.s = 0 := (mul_eq_zero.mp ha₁).resolve_left (Units.ne_zero _)
    exact (mul_eq_zero.mp h1).resolve_left h2
  have hr : C.r = 0 := by
    have h1 : 3 * C.r - C.s ^ 2 = 0 :=
      (mul_eq_zero.mp ha₂).resolve_left (pow_ne_zero 2 (Units.ne_zero _))
    rw [hs, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left h3
  have ht : C.t = 0 := by
    have h1 : 2 * C.t = 0 :=
      (mul_eq_zero.mp ha₃).resolve_left (pow_ne_zero 3 (Units.ne_zero _))
    exact (mul_eq_zero.mp h1).resolve_left h2
  simp only [hs, hr, ht, zero_mul, mul_zero, sub_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, add_zero] at ha₄ ha₆
  exact ⟨hs, hr, ht, ha₄.symm, ha₆.symm⟩

/--
[short_weierstrass_iso_backward_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma short_weierstrass_iso_backward_aux
  [Field k]
  {A B : k}
  {μ : kˣ} :
-- imply
  -- imply
  (⟨μ⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange k) • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve k) = ⟨0, 0, 0, (↑μ : k) ^ 4 * A, (↑μ : k) ^ 6 * B⟩ := by
-- proof
-- proof
  ext <;> simp [WeierstrassCurve.variableChange_def]

/--
[short_weierstrass_iso_iff_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma short_weierstrass_iso_iff_aux
  [Field k]
  {A B A' B' : k}
-- given
-- given
  (h2 : (2 : k) ≠ 0)
  (h3 : (3 : k) ≠ 0) :
-- imply
  -- imply
  (∃ C : WeierstrassCurve.VariableChange k, C • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve k) = ⟨0, 0, 0, A', B'⟩) ↔ (∃ μ : kˣ, A' = (↑μ : k) ^ 4 * A ∧ B' = (↑μ : k) ^ 6 * B) := by
-- proof
-- proof
  constructor
  ·
    rintro ⟨C, hC⟩
    obtain ⟨_, _, _, hA', hB'⟩ := short_weierstrass_iso_forward_aux h2 h3 hC
    exact ⟨C.u⁻¹, hA', hB'⟩
  ·
    rintro ⟨μ, hA', hB'⟩
    exact ⟨⟨μ⁻¹, 0, 0, 0⟩, by rw [hA', hB']; exact short_weierstrass_iso_backward_aux (μ := μ)⟩

/--
[jInvariant_scaling_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma jInvariant_scaling_aux
  [Field k]
  {A B μ : k}
-- given
-- given
  (hμ : μ ≠ 0) :
-- imply
  -- imply
  jInvariant (μ ^ 4 * A) (μ ^ 6 * B) = jInvariant A B := by
-- proof
-- proof
  unfold jInvariant
  have hμ12 : μ ^ 12 ≠ 0 := pow_ne_zero 12 hμ
  have h1 : 4 * (μ ^ 4 * A) ^ 3 + 27 * (μ ^ 6 * B) ^ 2 =
    μ ^ 12 * (4 * A ^ 3 + 27 * B ^ 2) := by ring
  rw [h1, show 1728 * (4 * (μ ^ 4 * A) ^ 3) = μ ^ 12 * (1728 * (4 * A ^ 3)) from by ring,
    mul_div_mul_left _ _ hμ12]

/--
[A_eq_zero_of_jInvariant_eq_zero_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma A_eq_zero_of_jInvariant_eq_zero_aux
  [Field k]
  {A B : k}
-- given
-- given
  (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
  (h2 : (2 : k) ≠ 0)
  (h3 : (3 : k) ≠ 0)
  (hj : jInvariant A B = 0) :
-- imply
  -- imply
  A = 0 := by
-- proof
-- proof
  unfold jInvariant at hj
  rw [div_eq_zero_iff] at hj
  obtain h | h := hj
  · rcases mul_eq_zero.mp h with h1728 | h4A3
    · have : (1728 : k) = 2 ^ 6 * 3 ^ 3 := by norm_num
      rw [this] at h1728
      exact absurd h1728 (mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3))
    · rcases mul_eq_zero.mp h4A3 with h4 | hA3
      · have : (4 : k) = 2 ^ 2 := by norm_num
        rw [this] at h4
        exact absurd h4 (pow_ne_zero 2 h2)
      · exact (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp hA3
  · exact absurd h hΔ

/--
[B_eq_zero_of_jInvariant_eq_1728_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma B_eq_zero_of_jInvariant_eq_1728_aux
  [Field k]
  {A B : k}
-- given
-- given
  (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
  (h2 : (2 : k) ≠ 0)
  (h3 : (3 : k) ≠ 0)
  (hj : jInvariant A B = 1728) :
-- imply
  -- imply
  B = 0 := by
-- proof
-- proof
  unfold jInvariant at hj
  rw [div_eq_iff hΔ] at hj
  have h1728 : (1728 : k) ≠ 0 := by
    have : (1728 : k) = 2 ^ 6 * 3 ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)
  have h27 : (27 : k) ≠ 0 := by
    have : (27 : k) = 3 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero 3 h3
  have heq : 4 * A ^ 3 = 4 * A ^ 3 + 27 * B ^ 2 := mul_left_cancel₀ h1728 hj
  have hB2 : 27 * B ^ 2 = 0 := by
    have : 4 * A ^ 3 + 27 * B ^ 2 - 4 * A ^ 3 = 0 := by rw [← heq]; ring
    simpa using this
  exact (pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp ((mul_eq_zero.mp hB2).resolve_left h27)

/--
[jInvariant_cross_multiply_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma jInvariant_cross_multiply_aux
  [Field k]
  {A B A' B' : k}
-- given
-- given
  (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
  (hΔ' : 4 * A' ^ 3 + 27 * B' ^ 2 ≠ 0)
  (h2 : (2 : k) ≠ 0)
  (h3 : (3 : k) ≠ 0)
  (hj : jInvariant A B = jInvariant A' B') :
-- imply
  -- imply
  A ^ 3 * (4 * A' ^ 3 + 27 * B' ^ 2) = A' ^ 3 * (4 * A ^ 3 + 27 * B ^ 2) := by
-- proof
-- proof
  unfold jInvariant at hj
  have h6912 : (6912 : k) ≠ 0 := by
    have : (6912 : k) = 2 ^ 8 * 3 ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero 8 h2) (pow_ne_zero 3 h3)
  rw [div_eq_div_iff hΔ hΔ'] at hj
  exact mul_left_cancel₀ h6912
    (show 6912 * (A ^ 3 * (4 * A' ^ 3 + 27 * B' ^ 2)) =
      6912 * (A' ^ 3 * (4 * A ^ 3 + 27 * B ^ 2)) by
      rw [show 6912 * (A ^ 3 * (4 * A' ^ 3 + 27 * B' ^ 2)) =
        1728 * (4 * A ^ 3) * (4 * A' ^ 3 + 27 * B' ^ 2) from by ring,
        show 6912 * (A' ^ 3 * (4 * A ^ 3 + 27 * B ^ 2)) =
        1728 * (4 * A' ^ 3) * (4 * A ^ 3 + 27 * B ^ 2) from by ring]
      exact hj)

/--
[jInvariant_cross_multiply_B_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma jInvariant_cross_multiply_B_aux
  [Field k]
  {A B A' B' : k}
-- given
-- given
  (h3 : (3 : k) ≠ 0)
  (hjcross : A ^ 3 * (4 * A' ^ 3 + 27 * B' ^ 2) = A' ^ 3 * (4 * A ^ 3 + 27 * B ^ 2)) :
-- imply
  -- imply
  B ^ 2 * (4 * A' ^ 3 + 27 * B' ^ 2) = B' ^ 2 * (4 * A ^ 3 + 27 * B ^ 2) := by
-- proof
-- proof
  have h27 : (27 : k) ≠ 0 := by
    have : (27 : k) = 3 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero 3 h3
  have hab : A ^ 3 * B' ^ 2 = A' ^ 3 * B ^ 2 :=
    mul_left_cancel₀ h27 (add_left_cancel
      (show 4 * A ^ 3 * A' ^ 3 + 27 * (A ^ 3 * B' ^ 2) =
        4 * A ^ 3 * A' ^ 3 + 27 * (A' ^ 3 * B ^ 2) by
        rw [show 4 * A ^ 3 * A' ^ 3 + 27 * (A ^ 3 * B' ^ 2) =
          A ^ 3 * (4 * A' ^ 3 + 27 * B' ^ 2) from by ring,
          show 4 * A ^ 3 * A' ^ 3 + 27 * (A' ^ 3 * B ^ 2) =
          A' ^ 3 * (4 * A ^ 3 + 27 * B ^ 2) from by ring]
        exact hjcross))
  rw [show B ^ 2 * (4 * A' ^ 3 + 27 * B' ^ 2) =
    4 * (A' ^ 3 * B ^ 2) + 27 * B ^ 2 * B' ^ 2 from by ring,
    show B' ^ 2 * (4 * A ^ 3 + 27 * B ^ 2) =
    4 * (A ^ 3 * B' ^ 2) + 27 * B ^ 2 * B' ^ 2 from by ring, hab]

/--
[jInvariant_converse_generic_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma jInvariant_converse_generic_aux
  [Field k]
  {A B A' B' : k}
-- given
-- given
  (h2 : (2 : k) ≠ 0)
  (h3 : (3 : k) ≠ 0)
  (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
  (hΔ' : 4 * A' ^ 3 + 27 * B' ^ 2 ≠ 0)
  (hA : A ≠ 0)
  (hB : B ≠ 0)
  (hA' : A' ≠ 0)
  (hB' : B' ≠ 0)
  (hj : jInvariant A B = jInvariant A' B') :
-- imply
  -- imply
  ∃ u : k, u ≠ 0 ∧ A' = u ^ 2 * A ∧ B' = u ^ 3 * B := by
-- proof
-- proof
  have hjcross := jInvariant_cross_multiply_aux hΔ hΔ' h2 h3 hj
  have hBcross := jInvariant_cross_multiply_B_aux h3 hjcross
  have hden : (4 * A ^ 3 + 27 * B ^ 2) * A' * B' ≠ 0 :=
    mul_ne_zero (mul_ne_zero hΔ hA') hB'
  refine ⟨A * B * (4 * A' ^ 3 + 27 * B' ^ 2) / ((4 * A ^ 3 + 27 * B ^ 2) * A' * B'),
    div_ne_zero (mul_ne_zero (mul_ne_zero hA hB) hΔ') hden, ?_, ?_⟩
  ·
    suffices h : (A * B * (4 * A' ^ 3 + 27 * B' ^ 2)) ^ 2 * A =
      A' * ((4 * A ^ 3 + 27 * B ^ 2) * A' * B') ^ 2 by
      rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hden)]
      exact h.symm
    calc (A * B * (4 * A' ^ 3 + 27 * B' ^ 2)) ^ 2 * A
      = (A ^ 3 * (4 * A' ^ 3 + 27 * B' ^ 2)) *
        (B ^ 2 * (4 * A' ^ 3 + 27 * B' ^ 2)) := by ring
      _ = (A' ^ 3 * (4 * A ^ 3 + 27 * B ^ 2)) *
        (B' ^ 2 * (4 * A ^ 3 + 27 * B ^ 2)) := by rw [hjcross, hBcross]
      _ = A' * ((4 * A ^ 3 + 27 * B ^ 2) * A' * B') ^ 2 := by ring
  ·
    suffices h : (A * B * (4 * A' ^ 3 + 27 * B' ^ 2)) ^ 3 * B =
      B' * ((4 * A ^ 3 + 27 * B ^ 2) * A' * B') ^ 3 by
      rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 3 hden)]
      exact h.symm
    calc (A * B * (4 * A' ^ 3 + 27 * B' ^ 2)) ^ 3 * B
      = (A ^ 3 * (4 * A' ^ 3 + 27 * B' ^ 2)) *
        (B ^ 2 * (4 * A' ^ 3 + 27 * B' ^ 2)) *
        (B ^ 2 * (4 * A' ^ 3 + 27 * B' ^ 2)) := by ring
      _ = (A' ^ 3 * (4 * A ^ 3 + 27 * B ^ 2)) *
        (B' ^ 2 * (4 * A ^ 3 + 27 * B ^ 2)) *
        (B' ^ 2 * (4 * A ^ 3 + 27 * B ^ 2)) := by rw [hjcross, hBcross]
      _ = B' * ((4 * A ^ 3 + 27 * B ^ 2) * A' * B') ^ 3 := by ring

/--
[jInvariant_eq_of_iso_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma jInvariant_eq_of_iso_aux
  [Field k]
  {A B A' B' μ : k}
-- given
-- given
  (hμ : μ ≠ 0)
  (hA' : A' = μ ^ 4 * A)
  (hB' : B' = μ ^ 6 * B) :
-- imply
  -- imply
  jInvariant A B = jInvariant A' B' := by
-- proof
-- proof
  rw [hA', hB', jInvariant_scaling_aux hμ]

/--
[jInvariant_converse_ne_zero_ne_1728_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma jInvariant_converse_ne_zero_ne_1728_aux
  [Field k]
  {A B A' B' : k}
-- given
-- given
  (h2 : (2 : k) ≠ 0)
  (h3 : (3 : k) ≠ 0)
  (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
  (hΔ' : 4 * A' ^ 3 + 27 * B' ^ 2 ≠ 0)
  (hj : jInvariant A B = jInvariant A' B')
  (hj0 : jInvariant A B ≠ 0)
  (hj1728 : jInvariant A B ≠ 1728) :
-- imply
  -- imply
  ∃ u : k, u ≠ 0 ∧ A' = u ^ 2 * A ∧ B' = u ^ 3 * B := by
-- proof
-- proof
  have hA : A ≠ 0 := by
    intro hA; apply hj0; rw [hA]; simp [jInvariant]
  have hA' : A' ≠ 0 := by
    intro hA'; apply hj0; rw [hj]; rw [hA']; simp [jInvariant]
  have hB : B ≠ 0 := by
    intro hB; apply hj1728
    simp only [jInvariant, hB, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, add_zero]
    rw [mul_div_cancel_right₀]
    have h4 : (4 : k) ≠ 0 := by
      have : (4 : k) = 2 ^ 2 := by norm_num
      rw [this]; exact pow_ne_zero 2 h2
    exact mul_ne_zero h4 (pow_ne_zero 3 hA)
  have hB' : B' ≠ 0 := by
    intro hB'
    by_cases hA'0 : A' = 0
    · apply hj0; rw [hj, hB', hA'0]; simp [jInvariant]
    · apply hj1728; rw [hj, hB']
      simp only [jInvariant, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, add_zero]
      rw [mul_div_cancel_right₀]
      have h4 : (4 : k) ≠ 0 := by
        have : (4 : k) = 2 ^ 2 := by norm_num
        rw [this]; exact pow_ne_zero 2 h2
      exact mul_ne_zero h4 (pow_ne_zero 3 hA'0)
  exact jInvariant_converse_generic_aux h2 h3 hΔ hΔ' hA hB hA' hB' hj

/--
[jInvariant_converse_eq_zero_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma jInvariant_converse_eq_zero_aux
  [Field k]
  {A B A' B' : k}
-- given
-- given
  (h2 : (2 : k) ≠ 0)
  (h3 : (3 : k) ≠ 0)
  (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
  (hΔ' : 4 * A' ^ 3 + 27 * B' ^ 2 ≠ 0)
  (hj : jInvariant A B = jInvariant A' B')
  (hj0 : jInvariant A B = 0) :
-- imply
  -- imply
  A = 0 ∧ A' = 0 := by
-- proof
-- proof
  exact ⟨A_eq_zero_of_jInvariant_eq_zero_aux hΔ h2 h3 hj0,
    A_eq_zero_of_jInvariant_eq_zero_aux hΔ' h2 h3 (hj ▸ hj0)⟩

/--
[jInvariant_converse_eq_1728_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma jInvariant_converse_eq_1728_aux
  [Field k]
  {A B A' B' : k}
-- given
-- given
  (h2 : (2 : k) ≠ 0)
  (h3 : (3 : k) ≠ 0)
  (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
  (hΔ' : 4 * A' ^ 3 + 27 * B' ^ 2 ≠ 0)
  (hj : jInvariant A B = jInvariant A' B')
  (hj1728 : jInvariant A B = 1728) :
-- imply
  -- imply
  B = 0 ∧ B' = 0 := by
-- proof
-- proof
  exact ⟨B_eq_zero_of_jInvariant_eq_1728_aux hΔ h2 h3 hj1728,
    B_eq_zero_of_jInvariant_eq_1728_aux hΔ' h2 h3 (hj ▸ hj1728)⟩

/--
[jInvariant_algebraMap_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma jInvariant_algebraMap_aux
  [Field k]
  [Field K]
  [Algebra k K]
  {A B : k} :
-- imply
  -- imply
  algebraMap k K (jInvariant A B) = jInvariant (algebraMap k K A) (algebraMap k K B) := by
-- proof
-- proof
  simp only [jInvariant, map_div₀, map_mul, map_pow, map_add, map_ofNat]

/--
[minpoly_natDegree_le_of_pow_eq_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma minpoly_natDegree_le_of_pow_eq_aux
  [Field k]
  [Field K]
  [Algebra k K]
  {μ : K}
  {a : k}
  {n : ℕ}
-- given
-- given
  (hn : 0 < n)
  (hμ : μ ^ n = algebraMap k K a) :
-- imply
  -- imply
  (minpoly k μ).natDegree ≤ n := by
-- proof
-- proof
  have hroot : aeval μ (X ^ n - C a : k[X]) = 0 := by simp [hμ]
  have hne : (X ^ n - C a : k[X]) ≠ 0 := X_pow_sub_C_ne_zero hn a
  calc (minpoly k μ).natDegree ≤ (X ^ n - C a : k[X]).natDegree :=
    natDegree_le_of_dvd (minpoly.dvd k μ hroot) hne
  _ = n := natDegree_X_pow_sub_C

/--
[isomorphic_over_algClosure_iff_jInvariant_eq_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma isomorphic_over_algClosure_iff_jInvariant_eq_aux
  [Field k]
  {A B A' B' : k}
-- given
-- given
  (h2 : (2 : k) ≠ 0)
  (h3 : (3 : k) ≠ 0)
  (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
  (hΔ' : 4 * A' ^ 3 + 27 * B' ^ 2 ≠ 0) :
-- imply
  -- imply
  (∃ μ : AlgebraicClosure k, μ ≠ 0 ∧ algebraMap k _ A' = μ ^ 4 * algebraMap k _ A ∧ algebraMap k _ B' = μ ^ 6 * algebraMap k _ B) ↔ jInvariant A B = jInvariant A' B' := by
-- proof
-- proof
  have hinj := (algebraMap k (AlgebraicClosure k)).injective
  constructor
  ·
    rintro ⟨μ, hμ, hA', hB'⟩
    apply hinj
    rw [jInvariant_algebraMap_aux, jInvariant_algebraMap_aux, hA', hB',
      jInvariant_scaling_aux hμ]
  ·
    intro hj
    by_cases hj0 : jInvariant A B = 0
    ·
      obtain ⟨hA0, hA'0⟩ := jInvariant_converse_eq_zero_aux h2 h3 hΔ hΔ' hj hj0
      subst hA0; subst hA'0
      have hB : B ≠ 0 := by intro hB; apply hΔ; rw [hB]; ring
      have hB' : B' ≠ 0 := by intro hB'; apply hΔ'; rw [hB']; ring
      obtain ⟨μ, hμ6⟩ := IsAlgClosed.exists_pow_nat_eq
        (algebraMap k (AlgebraicClosure k) (B' / B)) (by norm_num : 0 < 6)
      refine ⟨μ, ?_, ?_, ?_⟩
      · intro hμ0; rw [hμ0, zero_pow (by norm_num : 6 ≠ 0)] at hμ6
        exact hB' (div_eq_zero_iff.mp ((map_eq_zero_iff _ hinj).mp hμ6.symm)
          |>.elim id (absurd · hB))
      · simp [map_zero]
      · rw [hμ6, map_div₀, div_mul_cancel₀]
        rwa [map_ne_zero_iff _ hinj]
    · by_cases hj1728 : jInvariant A B = 1728
      ·
        obtain ⟨hB0, hB'0⟩ := jInvariant_converse_eq_1728_aux h2 h3 hΔ hΔ' hj hj1728
        subst hB0; subst hB'0
        have hA : A ≠ 0 := by intro hA; apply hΔ; rw [hA]; ring
        have hA' : A' ≠ 0 := by intro hA'; apply hΔ'; rw [hA']; ring
        obtain ⟨μ, hμ4⟩ := IsAlgClosed.exists_pow_nat_eq
          (algebraMap k (AlgebraicClosure k) (A' / A)) (by norm_num : 0 < 4)
        refine ⟨μ, ?_, ?_, ?_⟩
        · intro hμ0; rw [hμ0, zero_pow (by norm_num : 4 ≠ 0)] at hμ4
          exact hA' (div_eq_zero_iff.mp ((map_eq_zero_iff _ hinj).mp hμ4.symm)
            |>.elim id (absurd · hA))
        · rw [hμ4, map_div₀, div_mul_cancel₀]
          rwa [map_ne_zero_iff _ hinj]
        · simp [map_zero]
      ·
        obtain ⟨u, hu, hA'u, hB'u⟩ := jInvariant_converse_ne_zero_ne_1728_aux
          h2 h3 hΔ hΔ' hj hj0 hj1728
        obtain ⟨μ, hμsq⟩ := IsAlgClosed.exists_pow_nat_eq
          (algebraMap k (AlgebraicClosure k) u) (by norm_num : 0 < 2)
        refine ⟨μ, ?_, ?_, ?_⟩
        · intro hμ0; rw [hμ0, zero_pow (by norm_num : 2 ≠ 0)] at hμsq
          exact hu ((map_eq_zero_iff _ hinj).mp hμsq.symm)
        · rw [hA'u, map_mul, map_pow,
          show μ ^ 4 = (μ ^ 2) ^ 2 from by ring, hμsq]
        · rw [hB'u, map_mul, map_pow,
          show μ ^ 6 = (μ ^ 2) ^ 3 from by ring, hμsq]

/--
[shortWeierstrassCurve_c](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma shortWeierstrassCurve_c_eq
  [Field k]
  {A B : k} :
-- imply
  -- imply
  (shortWeierstrassCurve A B).c₄ = -48 * A := by
-- proof
-- proof
  apply shortWeierstrassCurve_c₄_aux

/--
[shortWeierstrassCurve_](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariant.lean)
-/
private lemma shortWeierstrassCurve_Delta_eq
  [Field k]
  {A B : k} :
-- imply
  -- imply
  (shortWeierstrassCurve A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
-- proof
-- proof
  apply main


-- created on 2026-10-23
-- updated on 2026-11-23

public alias shortWeierstrassCurve_c₄ := shortWeierstrassCurve_c₄_aux
public alias shortWeierstrassCurve_Δ := main
public alias four_ne_zero_of_two_ne_zero := four_ne_zero_of_two_ne_zero_aux
public alias sixteen_ne_zero_of_two_ne_zero := sixteen_ne_zero_of_two_ne_zero_aux
public alias shortWeierstrassCurve_isElliptic := shortWeierstrassCurve_isElliptic_aux
public alias j_eq_jInvariant := j_eq_jInvariant_aux
public alias jInvariant_of_A_eq_zero := jInvariant_of_A_eq_zero_aux
public alias jInvariant_of_B_eq_zero := jInvariant_of_B_eq_zero_aux
public alias twentyseven_ne_zero_of_three_ne_zero := twentyseven_ne_zero_of_three_ne_zero_aux
public alias onehundredeight_ne_zero := onehundredeight_ne_zero_aux
public alias seventeentwentyeight_ne_zero := seventeentwentyeight_ne_zero_aux
public alias jInvariant_surjective := jInvariant_surjective_aux
public alias short_weierstrass_iso_forward := short_weierstrass_iso_forward_aux
public alias short_weierstrass_iso_backward := short_weierstrass_iso_backward_aux
public alias short_weierstrass_iso_iff := short_weierstrass_iso_iff_aux
public alias jInvariant_scaling := jInvariant_scaling_aux
public alias A_eq_zero_of_jInvariant_eq_zero := A_eq_zero_of_jInvariant_eq_zero_aux
public alias B_eq_zero_of_jInvariant_eq_1728 := B_eq_zero_of_jInvariant_eq_1728_aux
public alias jInvariant_cross_multiply := jInvariant_cross_multiply_aux
public alias jInvariant_cross_multiply_B := jInvariant_cross_multiply_B_aux
public alias jInvariant_converse_generic := jInvariant_converse_generic_aux
public alias jInvariant_eq_of_iso := jInvariant_eq_of_iso_aux
public alias jInvariant_converse_ne_zero_ne_1728 := jInvariant_converse_ne_zero_ne_1728_aux
public alias jInvariant_converse_eq_zero := jInvariant_converse_eq_zero_aux
public alias jInvariant_converse_eq_1728 := jInvariant_converse_eq_1728_aux
public alias jInvariant_algebraMap := jInvariant_algebraMap_aux
public alias minpoly_natDegree_le_of_pow_eq := minpoly_natDegree_le_of_pow_eq_aux
public alias isomorphic_over_algClosure_iff_jInvariant_eq := isomorphic_over_algClosure_iff_jInvariant_eq_aux
