module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Def.v1.Atlas.GeometryOfManifolds.code.DifferentialForms.Part2
public import Def.v1.Atlas.GeometryOfManifolds.code.ConnectionsCurvature.Part8
public import Structure.ChernConnection.Function.Function.Function.Type.Type.EqMul.EqMul.All_Eq_AddDel_Dbar.Type.Eq_Mul_Del.Eq_Del
open Bundle NormedSpace DifferentialFormSpace
open scoped Manifold ContDiff Topology
open DifferentialFormSpace
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[gauge_transformation_curvature](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ConnectionsCurvature.lean)
-/
@[path]
private lemma main
  [Ring R]
  {d : R → R}
  {g g_inv A A' dg : R}
-- given
  (hg_left : g_inv * g = 1)
  (_hg_right : g * g_inv = 1)
  (h_gauge : g * A' = A * g + dg)
  (h_d_add : ∀ a b, d (a + b) = d a + d b)
  (h_leib_gA : d (g * A') = dg * A' + g * d A')
  (h_leib_Ag : d (A * g) = d A * g - A * dg)
  (h_dd_g : d dg = 0) :
-- imply
  d A' + A' * A' = g_inv * (d A + A * A) * g := by
-- proof
  have step1 : g * d A' = d A * g - A * dg - dg * A' := by
    have h1 : dg * A' + g * d A' = d A * g - A * dg := by
      have h2 : d (g * A') = d (A * g + dg) := by rw [h_gauge]
      rw [h_leib_gA] at h2
      rwa [h_d_add, h_leib_Ag, h_dd_g, add_zero] at h2
    calc g * d A' = dg * A' + g * d A' - dg * A' := by noncomm_ring
      _ = (d A * g - A * dg) - dg * A' := by rw [h1]
      _ = d A * g - A * dg - dg * A' := by noncomm_ring
  have step2 : g * (d A' + A' * A') = (d A + A * A) * g := by
    calc
      g * (d A' + A' * A') = g * d A' + g * A' * A' := by rw [mul_add, mul_assoc]
      _ = (d A * g - A * dg - dg * A') + (A * g + dg) * A' := by rw [step1, h_gauge]
      _ = d A * g - A * dg + A * (g * A') := by noncomm_ring
      _ = d A * g - A * dg + A * (A * g + dg) := by rw [h_gauge]
      _ = (d A + A * A) * g := by noncomm_ring
  calc
    d A' + A' * A' = g_inv * (g * (d A' + A' * A')) := by
      rw [← mul_assoc, hg_left, one_mul]
    _ = g_inv * ((d A + A * A) * g) := by rw [step2]
    _ = g_inv * (d A + A * A) * g := by rw [mul_assoc]


/--
[gauge_transformation_curvature](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ConnectionsCurvature.lean)
-/
public abbrev gauge_transformation_curvature := @_root_.main

/--
[totalChernForm_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ConnectionsCurvature.lean)
-/
@[path]
private lemma totalChernForm_def_path
  {r : ℕ}
  [CommRing R]
  {curvMatrix : Matrix (Fin r) (Fin r) R}
  {t : R} :
-- imply
  totalChernForm curvMatrix t = (1 + t • curvMatrix).det :=
-- proof
  rfl


/--
[totalChernForm_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ConnectionsCurvature.lean)
-/
public abbrev totalChernForm_def := @_root_.totalChernForm_def_path

/--
[totalChernFormWithScalar_eq_totalChernForm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ConnectionsCurvature.lean)
-/
@[path]
private lemma totalChernFormWithScalar_eq_totalChernForm_path
  {r : ℕ}
  [CommRing R]
  [Algebra ℂ R]
  {curvMatrix : Matrix (Fin r) (Fin r) R} :
-- imply
  totalChernFormWithScalar curvMatrix = totalChernForm curvMatrix (algebraMap ℂ R chernScalar) :=
-- proof
  rfl


/--
[totalChernFormWithScalar_eq_totalChernForm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ConnectionsCurvature.lean)
-/
public abbrev totalChernFormWithScalar_eq_totalChernForm := @_root_.totalChernFormWithScalar_eq_totalChernForm_path

/--
[totalChernFormWithScalar_rank_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ConnectionsCurvature.lean)
-/
@[path]
private lemma totalChernFormWithScalar_rank_one_path
  [CommRing R]
  [Algebra ℂ R]
  {curvMatrix : Matrix (Fin 1) (Fin 1) R} :
-- imply
  totalChernFormWithScalar curvMatrix = 1 + algebraMap ℂ R chernScalar * curvMatrix 0 0 := by
-- proof
  simp only [totalChernFormWithScalar, totalChernForm, Matrix.det_fin_one, Matrix.smul_apply,
    Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul]


/--
[totalChernFormWithScalar_rank_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ConnectionsCurvature.lean)
-/
public abbrev totalChernFormWithScalar_rank_one := @_root_.totalChernFormWithScalar_rank_one_path

/--
[chernClass_homog](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ConnectionsCurvature.lean)
-/
@[path]
private lemma chernClass_homog_path
  {r : ℕ}
  [CommRing R]
  [IsGradedFormAlgebra R]
  {curvMatrix : Matrix (Fin r) (Fin r) R}
  {t : R}
  {j : ℕ}
-- given
  (_ht : IsGradedFormAlgebra.IsHomog t 0)
  (_hR : CurvatureMatrixDegreeTwo curvMatrix) :
-- imply
  IsGradedFormAlgebra.IsHomog (chernClass curvMatrix t j) (2 * j) := by
-- proof
  unfold chernClass
  exact IsGradedFormAlgebra.proj_homog (2 * j) _


/--
[chernClass_homog](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ConnectionsCurvature.lean)
-/
public abbrev chernClass_homog := @_root_.chernClass_homog_path

/--
[chernClassWithScalar_homog](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ConnectionsCurvature.lean)
-/
@[path]
private lemma chernClassWithScalar_homog_path
  {r : ℕ}
  [CommRing R]
  [Algebra ℂ R]
  [IsGradedFormAlgebra R]
  {curvMatrix : Matrix (Fin r) (Fin r) R}
  {j : ℕ}
-- given
  (ht : ChernScalarHomogZero (R := R))
  (hR : CurvatureMatrixDegreeTwo curvMatrix) :
-- imply
  IsGradedFormAlgebra.IsHomog (chernClassWithScalar curvMatrix j) (2 * j) :=
-- proof
  chernClass_homog_path (curvMatrix := curvMatrix) (t := algebraMap ℂ R chernScalar)
    (j := j) ht hR


/--
[chernClassWithScalar_homog](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ConnectionsCurvature.lean)
-/
public abbrev chernClassWithScalar_homog := @_root_.chernClassWithScalar_homog_path

/--
[firstChernClassRep_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ConnectionsCurvature.lean)
-/
@[path]
private lemma firstChernClassRep_def_path
  {Ω : ℕ → Type*}
  [DifferentialFormSpace Ω VF]
  {curvature : Ω 2} :
-- imply
  firstChernClassRep (VF := VF) curvature = (1 / (2 * Real.pi)) • curvature :=
-- proof
  rfl


/--
[firstChernClassRep_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ConnectionsCurvature.lean)
-/
public abbrev firstChernClassRep_def := @_root_.firstChernClassRep_def_path

/--
[first_chern_form_closed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ConnectionsCurvature.lean)
-/
@[path]
private lemma first_chern_form_closed_path
  {Ω : ℕ → Type*}
  [inst : DifferentialFormSpace Ω VF]
  {curvature : Ω 2}
-- given
  (hcurv : inst.d curvature = 0) :
-- imply
  inst.d (firstChernClassRep (VF := VF) curvature) = 0 := by
-- proof
  simp only [firstChernClassRep_def_path]
  rw [inst.d_smul, hcurv, smul_zero]


-- created on 2026-10-23
-- updated on 2026-12-30