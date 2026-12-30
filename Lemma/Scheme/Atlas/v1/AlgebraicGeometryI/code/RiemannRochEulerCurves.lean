module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.RiemannRochEulerCurves
open RiemannRochCurves CanonicalSheafCurves RiemannRochEulerCurves
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[chi_rr_curve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma main
  {C : SmoothCompleteCurve}
  {r d : ℤ} :
-- imply
  C.χ (r, d) = d + r * (1 - C.g) := by
-- proof
  have := chi_eq_rr C r d
  linarith


/--
[chi_rr_curve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.chi_rr_curve := @_root_.main


/--
[chi_rr_curve_alt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma chi_rr_curve_alt_path
  {C : SmoothCompleteCurve}
  {r d : ℤ} :
-- imply
  C.χ (r, d) = d - r * (C.g - 1) :=
-- proof
  chi_eq_rr C r d


/--
[chi_rr_curve_alt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.chi_rr_curve_alt := @_root_.chi_rr_curve_alt_path


/--
[euler_char_additive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_additive_path
  {C : SmoothCompleteCurve}
  {a b : ℤ × ℤ} :
-- imply
  C.χ (a + b) = C.χ a + C.χ b :=
-- proof
  map_add C.χ a b


/--
[euler_char_additive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_additive := @_root_.euler_char_additive_path


/--
[euler_char_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_neg_path
  {C : SmoothCompleteCurve}
  {a : ℤ × ℤ} :
-- imply
  C.χ (-a) = -(C.χ a) :=
-- proof
  map_neg C.χ a


/--
[euler_char_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_neg := @_root_.euler_char_neg_path


/--
[euler_char_zsmul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_zsmul_path
  {C : SmoothCompleteCurve}
  {n : ℤ}
  {a : ℤ × ℤ} :
-- imply
  C.χ (n • a) = n • (C.χ a) :=
-- proof
  map_zsmul C.χ n a


/--
[euler_char_zsmul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_zsmul := @_root_.euler_char_zsmul_path


/--
[euler_char_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_zero_path
  {C : SmoothCompleteCurve} :
-- imply
  C.χ 0 = 0 :=
-- proof
  map_zero C.χ


/--
[euler_char_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_zero := @_root_.euler_char_zero_path


/--
[euler_char_determines_chi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_determines_chi_path
  {C : SmoothCompleteCurve}
  {f : ℤ × ℤ →+ ℤ}
-- given
  (hf_struct : f (1, 0) = 1 - C.g)
  (hf_sky : f (0, 1) = 1) :
-- imply
  ∀ p : ℤ × ℤ, f p = C.χ p := by
-- proof
  intro ⟨r, d⟩
  have hf := riemann_roch_curves_thm C.g f hf_struct hf_sky r d
  rw [hf, ← chi_eq_rr C r d]


/--
[euler_char_determines_chi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_determines_chi := @_root_.euler_char_determines_chi_path


/--
[euler_char_skyscraper](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_skyscraper_path
  {C : SmoothCompleteCurve} :
-- imply
  C.χ (0, 1) = 1 :=
-- proof
  C.hχ_sky


/--
[euler_char_skyscraper](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_skyscraper := @_root_.euler_char_skyscraper_path


/--
[euler_char_line_bundle](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_line_bundle_path
  {C : SmoothCompleteCurve}
  {d : ℤ} :
-- imply
  C.χ (1, d) = d + 1 - C.g := by
-- proof
  have := main C 1 d; linarith


/--
[euler_char_line_bundle](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_line_bundle := @_root_.euler_char_line_bundle_path


/--
[euler_char_torsion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_torsion_path
  {C : SmoothCompleteCurve}
  {d : ℤ} :
-- imply
  C.χ (0, d) = d := by
-- proof
  have := main C 0 d; linarith


/--
[euler_char_torsion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_torsion := @_root_.euler_char_torsion_path


/--
[euler_char_free](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_free_path
  {C : SmoothCompleteCurve}
  {r : ℤ} :
-- imply
  C.χ (r, 0) = r * (1 - C.g) := by
-- proof
  have := main C r 0; linarith


/--
[euler_char_free](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_free := @_root_.euler_char_free_path


/--
[euler_char_twist](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_twist_path
  {C : SmoothCompleteCurve}
  {r d n : ℤ} :
-- imply
  C.χ (r, d + n * r) = C.χ (r, d) + n * r := by
-- proof
  rw [main C r (d + n * r), main C r d]
  ring


/--
[euler_char_twist](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_twist := @_root_.euler_char_twist_path


/--
[euler_char_dual_line_bundle](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_dual_line_bundle_path
  {C : SmoothCompleteCurve}
  {d : ℤ} :
-- imply
  C.χ (1, d) + C.χ (1, C.degK - d) = 0 := by
-- proof
  rw [euler_char_line_bundle_path C d, euler_char_line_bundle_path C (C.degK - d)]
  have hK := deg_canonical_eq_2g_sub_2 C
  linarith


/--
[euler_char_dual_line_bundle](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_dual_line_bundle := @_root_.euler_char_dual_line_bundle_path


/--
[euler_char_serre_O_K](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_serre_O_K_path
  {C : SmoothCompleteCurve} :
-- imply
  C.χ (1, 0) + C.χ (1, C.degK) = 0 :=
-- proof
  serre_duality_chi C


/--
[euler_char_serre_O_K](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_serre_O_K := @_root_.euler_char_serre_O_K_path


/--
[h0_lower_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma h0_lower_bound_path
  {C : SmoothCompleteCurve}
-- given
  (d h0 h1 : ℤ)
  (hchi : C.χ (1, d) = h0 - h1)
  (hh1 : h1 ≥ 0) :
-- imply
  h0 ≥ d + 1 - C.g := by
-- proof
  have hRR := euler_char_line_bundle_path C d
  linarith


/--
[h0_lower_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.h0_lower_bound := @_root_.h0_lower_bound_path


/--
[h0_of_vanishing_h1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma h0_of_vanishing_h1_path
  {C : SmoothCompleteCurve}
-- given
  (d h0 : ℤ)
  (hchi : C.χ (1, d) = h0) :
-- imply
  h0 = d + 1 - C.g := by
-- proof
  have := euler_char_line_bundle_path C d
  linarith


/--
[h0_of_vanishing_h1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.h0_of_vanishing_h1 := @_root_.h0_of_vanishing_h1_path


/--
[euler_char_positive_slope](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_positive_slope_path
  {C : SmoothCompleteCurve}
  {r d : ℤ}
-- given
  (_hr : r > 0)
  (hd : d > r * (C.g - 1)) :
-- imply
  C.χ (r, d) > 0 := by
-- proof
  rw [chi_rr_curve_alt_path C r d]
  linarith


/--
[euler_char_positive_slope](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_positive_slope := @_root_.euler_char_positive_slope_path


/--
[euler_char_canonical_from_rr](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_canonical_from_rr_path
  {C : SmoothCompleteCurve} :
-- imply
  C.degK + 1 - C.g = C.g - 1 :=
-- proof
  chi_canonical_from_degree C


/--
[euler_char_canonical_from_rr](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_canonical_from_rr := @_root_.euler_char_canonical_from_rr_path


/--
[euler_char_P1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_P1_path
  {C : SmoothCompleteCurve}
  {d : ℤ}
-- given
  (hg : C.g = 0) :
-- imply
  C.χ (1, d) = d + 1 := by
-- proof
  rw [euler_char_line_bundle_path]; linarith


/--
[euler_char_P1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_P1 := @_root_.euler_char_P1_path


/--
[euler_char_elliptic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_elliptic_path
  {C : SmoothCompleteCurve}
  {d : ℤ}
-- given
  (hg : C.g = 1) :
-- imply
  C.χ (1, d) = d := by
-- proof
  rw [euler_char_line_bundle_path]; linarith


/--
[euler_char_elliptic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_elliptic := @_root_.euler_char_elliptic_path


/--
[euler_char_genus2_O](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_genus2_O_path
  {C : SmoothCompleteCurve}
-- given
  (hg : C.g = 2) :
-- imply
  C.χ (1, 0) = -1 := by
-- proof
  rw [chi_structure_sheaf_curve]; linarith


/--
[euler_char_genus2_O](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_genus2_O := @_root_.euler_char_genus2_O_path


/--
[mkCurve_euler_char](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma mkCurve_euler_char_path
  {g : ℕ}
  {r d : ℤ} :
-- imply
  (mkCurve g).χ (r, d) = d + r * (1 - (g : ℤ)) := by
-- proof
  have h := main (mkCurve g) r d
  simp only [mkCurve_genus] at h
  linarith


/--
[mkCurve_euler_char](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.mkCurve_euler_char := @_root_.mkCurve_euler_char_path


/--
[euler_char_degree_shift](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_degree_shift_path
  {C : SmoothCompleteCurve}
  {r d : ℤ} :
-- imply
  C.χ (r, d + 1) = C.χ (r, d) + 1 := by
-- proof
  rw [main C r (d + 1), main C r d]
  ring


/--
[euler_char_degree_shift](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_degree_shift := @_root_.euler_char_degree_shift_path


/--
[euler_char_rank_shift](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_rank_shift_path
  {C : SmoothCompleteCurve}
  {r d : ℤ} :
-- imply
  C.χ (r + 1, d) = C.χ (r, d) + (1 - C.g) := by
-- proof
  rw [main C (r + 1) d, main C r d]
  ring


/--
[euler_char_rank_shift](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_rank_shift := @_root_.euler_char_rank_shift_path


/--
[euler_char_minus_trivial](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_minus_trivial_path
  {C : SmoothCompleteCurve}
  {r d : ℤ} :
-- imply
  C.χ (r, d) - C.χ (r, 0) = d := by
-- proof
  rw [main C r d, main C r 0]
  ring


/--
[euler_char_minus_trivial](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev RiemannRochEulerCurves.euler_char_minus_trivial := @_root_.euler_char_minus_trivial_path


/--
[chi_structure_sheaf_curve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma chi_structure_sheaf_curve_eq_path
  {C : SmoothCompleteCurve} :
-- imply
  C.χ (1, 0) = 1 - C.g := by
-- proof
  apply RiemannRochEulerCurves.chi_structure_sheaf_curve C


/--
[chi_structure_sheaf_curve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
public abbrev chi_structure_sheaf_curve_eq := @_root_.chi_structure_sheaf_curve_eq_path

/--
[euler_char_canonical](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannRochEulerCurves.lean)
-/
@[path]
private lemma euler_char_canonical_eq_path
  {C : SmoothCompleteCurve} :
-- imply
  C.χ (1, C.degK) = C.g - 1 := by
-- proof
  apply RiemannRochEulerCurves.euler_char_canonical C


-- created on 2026-10-23
-- updated on 2026-12-30