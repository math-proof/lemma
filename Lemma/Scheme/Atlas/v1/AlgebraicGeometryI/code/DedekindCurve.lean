module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.DedekindCurve
open nonZeroDivisors RiemannRochCurves CanonicalSheafCurves DedekindCurve
open scoped TensorProduct
open RiemannRochCurves CanonicalSheafCurves
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[DedekindCurve.h1_O_eq_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
@[path]
private lemma main
-- imply
  ∀ (k : Type*) [Field k] (A : Type*) [CommRing A] [IsDomain A] [IsDedekindDomain A] [Algebra k A] [Module.Finite k A], DedekindCurve.h1_O k A = Module.finrank k (Ω[A⁄k]) :=
-- proof
  fun _ _ _ _ _ _ _ _ => rfl


/--
[DedekindCurve.h1_O_eq_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
public abbrev DedekindCurve.h1_O_eq_genus := @_root_.main

/--
[DedekindCurve.h1_sky_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
@[path]
private lemma h1_sky_eq_zero_path
-- imply
  ∀ (k : Type*) [Field k] (A : Type*) [CommRing A] [IsDomain A] [IsDedekindDomain A] [Algebra k A] [Module.Finite k A], DedekindCurve.h1_sky k A = 0 :=
-- proof
  fun _ _ _ _ _ _ _ _ => rfl
variable {k : Type*} [Field k]


/--
[DedekindCurve.h1_sky_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
public abbrev DedekindCurve.h1_sky_eq_zero := @_root_.h1_sky_eq_zero_path


/--
[cohChi_struct](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
@[path]
private lemma cohChi_struct_path
  [Field k]
  {C : DedekindCurve k} :
-- imply
  C.cohChi (1, 0) = 1 - (h1_O k C.A : ℤ) := by
-- proof
  simp [cohChi]


/--
[cohChi_struct](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
public abbrev DedekindCurve.DedekindCurve.cohChi_struct := @_root_.cohChi_struct_path


/--
[cohChi_sky](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
@[path]
private lemma cohChi_sky_path
  [Field k]
  {C : DedekindCurve k} :
-- imply
  C.cohChi (0, 1) = 1 - (h1_sky k C.A : ℤ) := by
-- proof
  simp [cohChi]


/--
[cohChi_sky](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
public abbrev DedekindCurve.DedekindCurve.cohChi_sky := @_root_.cohChi_sky_path


/--
[cohChi_struct_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
@[path]
private lemma cohChi_struct_eq_path
  [Field k]
  {C : DedekindCurve k} :
-- imply
  C.cohChi (1, 0) = 1 - (C.ddGenus : ℤ) := by
-- proof
  simp only [cohChi_struct_path, h1_O_eq_genus, ddGenus]


/--
[cohChi_struct_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
public abbrev DedekindCurve.DedekindCurve.cohChi_struct_eq := @_root_.cohChi_struct_eq_path


/--
[cohChi_sky_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
@[path]
private lemma cohChi_sky_eq_path
  [Field k]
  {C : DedekindCurve k} :
-- imply
  C.cohChi (0, 1) = 1 := by
-- proof
  rw [cohChi_sky_path, h1_sky_eq_zero]; simp


/--
[cohChi_sky_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
public abbrev DedekindCurve.DedekindCurve.cohChi_sky_eq := @_root_.cohChi_sky_eq_path


/--
[cohChi_eq_rrHom](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
@[path]
private lemma cohChi_eq_rrHom_path
  [Field k]
  {C : DedekindCurve k} :
-- imply
  C.cohChi = RiemannRochCurves.rrHom (C.ddGenus : ℤ) :=
-- proof
  RiemannRochCurves.additive_homs_eq_of_generators_eq C.cohChi
    (RiemannRochCurves.rrHom (C.ddGenus : ℤ))
    (by rw [C.cohChi_struct_eq, RiemannRochCurves.rr_value_structure_sheaf])
    (by rw [C.cohChi_sky_eq, RiemannRochCurves.rr_value_skyscraper])


/--
[cohChi_eq_rrHom](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
public abbrev DedekindCurve.DedekindCurve.cohChi_eq_rrHom := @_root_.cohChi_eq_rrHom_path


/--
[eulerCharO_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
@[path]
private lemma eulerCharO_eq_path
  [Field k]
  {C : DedekindCurve k} :
-- imply
  C.eulerCharO = 1 - (C.ddGenus : ℤ) :=
-- proof
  rfl


/--
[eulerCharO_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
public abbrev DedekindCurve.DedekindCurve.eulerCharO_eq := @_root_.eulerCharO_eq_path


/--
[degK_eq_2g_sub_2](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
@[path]
private lemma degK_eq_2g_sub_2_path
  [Field k]
  {C : DedekindCurve k} :
-- imply
  C.degK = 2 * (C.ddGenus : ℤ) - 2 :=
-- proof
  rfl


/--
[degK_eq_2g_sub_2](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
public abbrev DedekindCurve.DedekindCurve.degK_eq_2g_sub_2 := @_root_.degK_eq_2g_sub_2_path


/--
[toSmoothCompleteCurve_rr](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
@[path]
private lemma toSmoothCompleteCurve_rr_path
  [Field k]
  {C : DedekindCurve k}
  {r d : ℤ} :
-- imply
  C.toSmoothCompleteCurve.χ (r, d) = d - r * ((C.ddGenus : ℤ) - 1) :=
-- proof
  CanonicalSheafCurves.chi_eq_rr C.toSmoothCompleteCurve r d


/--
[toSmoothCompleteCurve_rr](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
public abbrev DedekindCurve.DedekindCurve.toSmoothCompleteCurve_rr := @_root_.toSmoothCompleteCurve_rr_path


/--
[h1_O_sheaf_eq_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
@[path]
private lemma h1_O_sheaf_eq_genus_path
  [Field k] :
-- imply
  ∀ (k : Type*) [Field k] (A : Type*) [CommRing A] [IsDomain A] [IsDedekindDomain A] [Algebra k A] [Module.Finite k A], h1_O_sheaf k A = Module.finrank k (Ω[A⁄k]) :=
-- proof
  fun _ _ _ _ _ _ _ _ => rfl


/--
[h1_O_sheaf_eq_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
public abbrev DedekindCurve.DedekindCurve.h1_O_sheaf_eq_genus := @_root_.h1_O_sheaf_eq_genus_path


/--
[eulerCharO_sheaf_eq_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
@[path]
private lemma eulerCharO_sheaf_eq_formula_path
  [Field k] :
-- imply
  ∀ (k : Type*) [Field k] (A : Type*) [CommRing A] [IsDomain A] [IsDedekindDomain A] [Algebra k A] [Module.Finite k A], eulerCharO_sheaf k A = 1 - (Module.finrank k (Ω[A⁄k]) : ℤ) :=
-- proof
  fun _ _ _ _ _ _ _ _ => rfl


/--
[eulerCharO_sheaf_eq_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
public abbrev DedekindCurve.DedekindCurve.eulerCharO_sheaf_eq_formula := @_root_.eulerCharO_sheaf_eq_formula_path


/--
[degK_sheaf_eq_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DedekindCurve.lean)
-/
@[path]
private lemma degK_sheaf_eq_formula_path
  [Field k] :
-- imply
  ∀ (k : Type*) [Field k] (A : Type*) [CommRing A] [IsDomain A] [IsDedekindDomain A] [Algebra k A] [Module.Finite k A], degK_sheaf k A = 2 * (Module.finrank k (Ω[A⁄k]) : ℤ) - 2 :=
-- proof
  fun _ _ _ _ _ _ _ _ => rfl


-- created on 2026-10-23
-- updated on 2026-12-30