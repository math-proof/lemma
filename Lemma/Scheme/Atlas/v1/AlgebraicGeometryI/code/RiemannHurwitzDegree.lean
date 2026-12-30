module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.RiemannHurwitzDegree
open RiemannHurwitzFormula CanonicalSheafCurves RiemannHurwitzDegree
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[riemann_hurwitz_genus_form](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma main
  {f : CurveCoverData}
-- given
  (h_decomp : f.morphism.deg_KX = f.morphism.degree * f.morphism.deg_KY + f.morphism.deg_R) :
-- imply
  2 * f.source.g - 2 = f.morphism.degree * (2 * f.target.g - 2) + f.morphism.deg_R := by
-- proof
  have hX := deg_canonical_eq_2g_sub_2 f.source
  have hY := deg_canonical_eq_2g_sub_2 f.target
  rw [f.h_degK_X, hX] at h_decomp
  rw [f.h_degK_Y, hY] at h_decomp
  linarith


/--
[riemann_hurwitz_genus_form](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.riemann_hurwitz_genus_form := @_root_.main


/--
[riemann_hurwitz_genus_solve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma riemann_hurwitz_genus_solve_path
  {f : CurveCoverData}
-- given
  (h_decomp : f.morphism.deg_KX = f.morphism.degree * f.morphism.deg_KY + f.morphism.deg_R) :
-- imply
  2 * f.source.g = f.morphism.degree * (2 * f.target.g - 2) + f.morphism.deg_R + 2 := by
-- proof
  have := main f h_decomp
  linarith


/--
[riemann_hurwitz_genus_solve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.riemann_hurwitz_genus_solve := @_root_.riemann_hurwitz_genus_solve_path


/--
[riemann_hurwitz_genus_lower_bound_cover](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma riemann_hurwitz_genus_lower_bound_cover_path
  {f : CurveCoverData}
-- given
  (h_decomp : f.morphism.deg_KX = f.morphism.degree * f.morphism.deg_KY + f.morphism.deg_R) :
-- imply
  2 * f.source.g - 2 ≥ f.morphism.degree * (2 * f.target.g - 2) := by
-- proof
  have hRH := main f h_decomp
  linarith [f.morphism.h_deg_R_nonneg]


/--
[riemann_hurwitz_genus_lower_bound_cover](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.riemann_hurwitz_genus_lower_bound_cover := @_root_.riemann_hurwitz_genus_lower_bound_cover_path


/--
[riemann_hurwitz_P1_genus_form](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma riemann_hurwitz_P1_genus_form_path
  {g_X n degR : ℤ}
-- given
  (h_RH : 2 * g_X - 2 = n * (2 * 0 - 2) + degR) :
-- imply
  2 * g_X - 2 = -2 * n + degR := by
-- proof
linarith


/--
[riemann_hurwitz_P1_genus_form](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.riemann_hurwitz_P1_genus_form := @_root_.riemann_hurwitz_P1_genus_form_path


/--
[riemann_hurwitz_P1_genus_solve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma riemann_hurwitz_P1_genus_solve_path
  {g n degR : ℤ}
-- given
  (h_RH : 2 * g - 2 = -2 * n + degR) :
-- imply
  2 * g = degR - 2 * n + 2 := by
-- proof
linarith


/--
[riemann_hurwitz_P1_genus_solve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.riemann_hurwitz_P1_genus_solve := @_root_.riemann_hurwitz_P1_genus_solve_path


/--
[simple_ramification_degR](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma simple_ramification_degR_path
  {r : ℤ} :
-- imply
  r * ((2 : ℤ) - 1) = r := by
-- proof
ring


/--
[simple_ramification_degR](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.simple_ramification_degR := @_root_.simple_ramification_degR_path


/--
[riemann_hurwitz_simple_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma riemann_hurwitz_simple_genus_path
  {g n r : ℤ}
-- given
  (h_RH : 2 * g - 2 = -2 * n + r * (2 - 1)) :
-- imply
  2 * g - 2 = -2 * n + r := by
-- proof
linarith


/--
[riemann_hurwitz_simple_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.riemann_hurwitz_simple_genus := @_root_.riemann_hurwitz_simple_genus_path


/--
[simple_ramification_count](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma simple_ramification_count_path
  {g n r : ℤ}
-- given
  (h_RH : 2 * g - 2 = -2 * n + r) :
-- imply
  r = 2 * g + 2 * n - 2 := by
-- proof
linarith
section GenusComputations

end RiemannHurwitzDegree


/--
[simple_ramification_count](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.simple_ramification_count := @_root_.simple_ramification_count_path


/--
[genus_hyperelliptic_from_curves](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma genus_hyperelliptic_from_curves_path
  {g : ℕ} :
-- imply
  let X := mkCurve g let Y := mkCurve 0 2 * X.g - 2 = 2 * (2 * Y.g - 2) + (2 * (g : ℤ) + 2) := by
-- proof
  simp [mkCurve]
  ring


/--
[genus_hyperelliptic_from_curves](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.genus_hyperelliptic_from_curves := @_root_.genus_hyperelliptic_from_curves_path


/--
[hyperelliptic_genus_from_branch_points](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma hyperelliptic_genus_from_branch_points_path
  {g b : ℤ}
-- given
  (h_RH : 2 * g - 2 = 2 * (-2 : ℤ) + b) :
-- imply
  2 * g = b - 2 := by
-- proof
linarith


/--
[hyperelliptic_genus_from_branch_points](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.hyperelliptic_genus_from_branch_points := @_root_.hyperelliptic_genus_from_branch_points_path


/--
[genus_plane_quartic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma genus_plane_quartic_path
-- imply
  let d : ℤ := 4 let g : ℤ := 3 2 * g - 2 = d * (d - 3) := by
-- proof
norm_num


/--
[genus_plane_quartic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.genus_plane_quartic := @_root_.genus_plane_quartic_path


/--
[plane_quartic_degK](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma plane_quartic_degK_path
-- imply
  (4 : ℤ) * (4 - 3) = 2 * 3 - 2 := by
-- proof
norm_num


/--
[plane_quartic_degK](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.plane_quartic_degK := @_root_.plane_quartic_degK_path


/--
[plane_quartic_as_cover_P1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma plane_quartic_as_cover_P1_path
-- imply
  (2 : ℤ) * 3 - 2 = -2 * 4 + 12 := by
-- proof
norm_num


/--
[plane_quartic_as_cover_P1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.plane_quartic_as_cover_P1 := @_root_.plane_quartic_as_cover_P1_path


/--
[plane_quartic_ramification_count](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma plane_quartic_ramification_count_path
-- imply
  2 * (3 : ℤ) + 2 * 4 - 2 = 12 := by
-- proof
norm_num


/--
[plane_quartic_ramification_count](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.plane_quartic_ramification_count := @_root_.plane_quartic_ramification_count_path


/--
[genus_plane_quintic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma genus_plane_quintic_path
-- imply
  let d : ℤ := 5 let g : ℤ := 6 2 * g - 2 = d * (d - 3) := by
-- proof
norm_num


/--
[genus_plane_quintic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.genus_plane_quintic := @_root_.genus_plane_quintic_path


/--
[genus_degree3_cover_4_total_ram](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma genus_degree3_cover_4_total_ram_path
-- imply
  let n : ℤ := 3 let r : ℤ := 4 let e : ℤ := 3 let degR := r * (e - 1) let g : ℤ := 2 2 * g - 2 = -2 * n + degR := by
-- proof
norm_num


/--
[genus_degree3_cover_4_total_ram](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.genus_degree3_cover_4_total_ram := @_root_.genus_degree3_cover_4_total_ram_path


/--
[genus_degree3_cover_6_simple_ram](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma genus_degree3_cover_6_simple_ram_path
-- imply
  let n : ℤ := 3 let degR : ℤ := 6 let g : ℤ := 1 2 * g - 2 = -2 * n + degR := by
-- proof
norm_num


/--
[genus_degree3_cover_6_simple_ram](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.genus_degree3_cover_6_simple_ram := @_root_.genus_degree3_cover_6_simple_ram_path


/--
[genus_unramified_double_cover_genus2](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma genus_unramified_double_cover_genus2_path
-- imply
  let C_X := mkCurve 3 let C_Y := mkCurve 2 2 * C_X.g - 2 = 2 * (2 * C_Y.g - 2) + 0 := by
-- proof
  simp [mkCurve]


/--
[genus_unramified_double_cover_genus2](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.genus_unramified_double_cover_genus2 := @_root_.genus_unramified_double_cover_genus2_path


/--
[genus_etale_cover](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma genus_etale_cover_path
  {g_X g_Y n : ℤ}
-- given
  (h_RH : 2 * g_X - 2 = n * (2 * g_Y - 2)) :
-- imply
  g_X = n * (g_Y - 1) + 1 := by
-- proof
linarith
section LurothBound

end RiemannHurwitzDegree


/--
[genus_etale_cover](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.genus_etale_cover := @_root_.genus_etale_cover_path


/--
[luroth_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma luroth_bound_path
  {n degR : ℤ}
  {g_X : ℤ}
-- given
  (hg : g_X ≥ 0)
  (h_RH : 2 * g_X - 2 = -2 * n + degR) :
-- imply
  degR ≥ 2 * n - 2 := by
-- proof
linarith


/--
[luroth_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.RiemannHurwitzDegree.luroth_bound := @_root_.luroth_bound_path


/--
[luroth_bound_alt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma luroth_bound_alt_path
  {n degR : ℤ}
  {g_X : ℤ}
-- given
  (hg : g_X ≥ 0)
  (h_RH : 2 * g_X - 2 = -2 * n + degR) :
-- imply
  degR ≥ 2 * (n - 1) := by
-- proof
linarith


/--
[luroth_bound_alt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.RiemannHurwitzDegree.luroth_bound_alt := @_root_.luroth_bound_alt_path


/--
[genus_nonneg_constraint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma genus_nonneg_constraint_path
  {g_X n degR : ℤ}
-- given
  (hg_X : g_X ≥ 0)
  (h_RH : 2 * g_X - 2 = -2 * n + degR) :
-- imply
  degR ≥ 2 * n - 2 := by
-- proof
linarith


/--
[genus_nonneg_constraint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.RiemannHurwitzDegree.genus_nonneg_constraint := @_root_.genus_nonneg_constraint_path


/--
[hyperelliptic_min_branch_points](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma hyperelliptic_min_branch_points_path
  {g_X : ℤ}
  {b : ℤ}
-- given
  (hg : g_X ≥ 0)
  (h_RH : 2 * g_X - 2 = 2 * (-2 : ℤ) + b) :
-- imply
  b ≥ 2 := by
-- proof
linarith


/--
[hyperelliptic_min_branch_points](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.RiemannHurwitzDegree.hyperelliptic_min_branch_points := @_root_.hyperelliptic_min_branch_points_path


/--
[degree3_min_ramification](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma degree3_min_ramification_path
  {g_X : ℤ}
  {degR : ℤ}
-- given
  (hg : g_X ≥ 0)
  (h_RH : 2 * g_X - 2 = -2 * 3 + degR) :
-- imply
  degR ≥ 4 := by
-- proof
linarith


/--
[degree3_min_ramification](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.RiemannHurwitzDegree.degree3_min_ramification := @_root_.degree3_min_ramification_path


/--
[riemann_hurwitz_parity](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma riemann_hurwitz_parity_path
  {g_X g_Y n degR : ℤ}
-- given
  (h_RH : 2 * g_X - 2 = n * (2 * g_Y - 2) + degR) :
-- imply
  ∃ k : ℤ, degR = 2 * k := by
-- proof
  use g_X - 1 - n * (g_Y - 1)
  linarith


/--
[riemann_hurwitz_parity](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.RiemannHurwitzDegree.riemann_hurwitz_parity := @_root_.riemann_hurwitz_parity_path


/--
[ellipticCoverP1_source_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma ellipticCoverP1_source_genus_path
-- imply
  ellipticCoverP1.source.g = 1 := by
-- proof
  simp [ellipticCoverP1, CurveCoverData.mk', mkCurve]


/--
[ellipticCoverP1_source_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.RiemannHurwitzDegree.ellipticCoverP1_source_genus := @_root_.ellipticCoverP1_source_genus_path


/--
[ellipticCoverP1_target_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma ellipticCoverP1_target_genus_path
-- imply
  ellipticCoverP1.target.g = 0 := by
-- proof
  simp [ellipticCoverP1, CurveCoverData.mk', mkCurve]


/--
[ellipticCoverP1_target_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.RiemannHurwitzDegree.ellipticCoverP1_target_genus := @_root_.ellipticCoverP1_target_genus_path


/--
[ellipticCoverP1_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma ellipticCoverP1_degree_path
-- imply
  ellipticCoverP1.morphism.degree = 2 := by
-- proof
  simp [ellipticCoverP1, CurveCoverData.mk']


/--
[ellipticCoverP1_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.RiemannHurwitzDegree.ellipticCoverP1_degree := @_root_.ellipticCoverP1_degree_path


/--
[ellipticCoverP1_degR](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma ellipticCoverP1_degR_path
-- imply
  ellipticCoverP1.morphism.deg_R = 4 := by
-- proof
  simp [ellipticCoverP1, CurveCoverData.mk']


/--
[ellipticCoverP1_degR](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.RiemannHurwitzDegree.ellipticCoverP1_degR := @_root_.ellipticCoverP1_degR_path


/--
[ellipticCoverP1_RH](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma ellipticCoverP1_RH_path
-- imply
  2 * ellipticCoverP1.source.g - 2 = ellipticCoverP1.morphism.degree * (2 * ellipticCoverP1.target.g - 2) + ellipticCoverP1.morphism.deg_R :=
-- proof
  main ellipticCoverP1 (by simp [ellipticCoverP1, CurveCoverData.mk', mkCurve])


/--
[ellipticCoverP1_RH](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.RiemannHurwitzDegree.ellipticCoverP1_RH := @_root_.ellipticCoverP1_RH_path


/--
[genus2CoverP1_source_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma genus2CoverP1_source_genus_path
-- imply
  genus2CoverP1.source.g = 2 := by
-- proof
  simp [genus2CoverP1, CurveCoverData.mk', mkCurve]


/--
[genus2CoverP1_source_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.RiemannHurwitzDegree.genus2CoverP1_source_genus := @_root_.genus2CoverP1_source_genus_path


/--
[genus2CoverP1_RH](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma genus2CoverP1_RH_path
-- imply
  2 * genus2CoverP1.source.g - 2 = genus2CoverP1.morphism.degree * (2 * genus2CoverP1.target.g - 2) + genus2CoverP1.morphism.deg_R :=
-- proof
  main genus2CoverP1 (by simp [genus2CoverP1, CurveCoverData.mk', mkCurve])


/--
[genus2CoverP1_RH](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.RiemannHurwitzDegree.genus2CoverP1_RH := @_root_.genus2CoverP1_RH_path


/--
[genus3CoverP1_RH](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma genus3CoverP1_RH_path
-- imply
  2 * genus3CoverP1.source.g - 2 = genus3CoverP1.morphism.degree * (2 * genus3CoverP1.target.g - 2) + genus3CoverP1.morphism.deg_R :=
-- proof
  main genus3CoverP1 (by simp [genus3CoverP1, CurveCoverData.mk', mkCurve])


/--
[genus3CoverP1_RH](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.RiemannHurwitzDegree.genus3CoverP1_RH := @_root_.genus3CoverP1_RH_path


/--
[hyperellipticCover_source_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma hyperellipticCover_source_genus_path
  {g : ℕ} :
-- imply
  (hyperellipticCover g).source.g = (g : ℤ) := by
-- proof
  simp [hyperellipticCover, CurveCoverData.mk', mkCurve]


/--
[hyperellipticCover_source_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.RiemannHurwitzDegree.hyperellipticCover_source_genus := @_root_.hyperellipticCover_source_genus_path


/--
[hyperellipticCover_target_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma hyperellipticCover_target_genus_path
  {g : ℕ} :
-- imply
  (hyperellipticCover g).target.g = 0 := by
-- proof
  simp [hyperellipticCover, CurveCoverData.mk', mkCurve]


/--
[hyperellipticCover_target_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.RiemannHurwitzDegree.hyperellipticCover_target_genus := @_root_.hyperellipticCover_target_genus_path


/--
[hyperellipticCover_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma hyperellipticCover_degree_path
  {g : ℕ} :
-- imply
  (hyperellipticCover g).morphism.degree = 2 := by
-- proof
  simp [hyperellipticCover, CurveCoverData.mk']


/--
[hyperellipticCover_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.RiemannHurwitzDegree.hyperellipticCover_degree := @_root_.hyperellipticCover_degree_path


/--
[hyperellipticCover_degR](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma hyperellipticCover_degR_path
  {g : ℕ} :
-- imply
  (hyperellipticCover g).morphism.deg_R = 2 * (g : ℤ) + 2 := by
-- proof
  simp [hyperellipticCover, CurveCoverData.mk']


/--
[hyperellipticCover_degR](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
public abbrev RiemannHurwitzDegree.RiemannHurwitzDegree.RiemannHurwitzDegree.hyperellipticCover_degR := @_root_.hyperellipticCover_degR_path


/--
[riemann_hurwitz_degree_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzDegree.lean)
-/
@[path]
private lemma riemann_hurwitz_degree_formula_path
  {f : CurveCovering} :
-- imply
  f.X.degK = f.n * f.Y.degK + f.deg_R :=
-- proof
  f.degK_eq


-- created on 2026-10-23
-- updated on 2026-12-30