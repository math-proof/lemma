module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[viviani_range_points](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Euclidean/Viviani.lean)
-/
@[path]
private lemma main {X : Type*} (A B C : X) :
  Set.range (![A, B, C] : Fin 3 → X) = {A, B, C} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · intro hx
    obtain rfl | rfl | rfl := hx
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩


/--
[viviani_range_points](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Euclidean/Viviani.lean)
-/
public abbrev MetaMathlibExt.viviani_range_points := @_root_.main



/--
[viviani_affineIndependent](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Euclidean/Viviani.lean)
-/
@[path]
private lemma viviani_affineIndependent_path
  (A B C P : EuclideanSpace ℝ (Fin 2))
  (hP : P ∈ interior (convexHull ℝ {A, B, C})) :
  AffineIndependent ℝ (![A, B, C] : Fin 3 → EuclideanSpace ℝ (Fin 2)) := by
  have hspan : affineSpan ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior ⟨P, hP⟩
  rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ _ (n := 2) (by norm_num)]
  have hvspan :
    vectorSpan ℝ (Set.range (![A, B, C] : Fin 3 → EuclideanSpace ℝ (Fin 2))) = ⊤ := by
    rw [← direction_affineSpan, main, hspan, AffineSubspace.direction_top]
  rw [hvspan, finrank_top]
  norm_num


/--
[viviani_affineIndependent](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Euclidean/Viviani.lean)
-/
public abbrev MetaMathlibExt.viviani_affineIndependent := @_root_.viviani_affineIndependent_path



/--
[viviani_infDist_eq_dist_midpoint](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Euclidean/Viviani.lean)
-/
@[path]
private lemma viviani_infDist_eq_dist_midpoint_path
  (A B C : EuclideanSpace ℝ (Fin 2)) (h : dist A B = dist A C) :
  Metric.infDist A ↑(affineSpan ℝ {B, C}) = dist A (midpoint ℝ B C) := by
  let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := affineSpan ℝ {B, C}
  have hmid : midpoint ℝ B C ∈ L := by
    rw [← lineMap_inv_two]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hperp : A ∈ AffineSubspace.perpBisector B C :=
    AffineSubspace.mem_perpBisector_iff_dist_eq.mpr h
  have horth : A -ᵥ midpoint ℝ B C ∈ L.directionᗮ := by
    change A -ᵥ midpoint ℝ B C ∈ (affineSpan ℝ {B, C}).directionᗮ
    rw [direction_affineSpan, vectorSpan_pair_rev,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact AffineSubspace.mem_perpBisector_iff_inner_eq_zero'.mp hperp
  have hproj :
    (EuclideanGeometry.orthogonalProjection L A : EuclideanSpace ℝ (Fin 2)) = midpoint ℝ B C :=
    EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem.mpr ⟨hmid, horth⟩
  change Metric.infDist A (L : Set (EuclideanSpace ℝ (Fin 2))) = _
  rw [← EuclideanGeometry.dist_orthogonalProjection_eq_infDist L A, hproj]


/--
[viviani_infDist_eq_dist_midpoint](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Euclidean/Viviani.lean)
-/
public abbrev MetaMathlibExt.viviani_infDist_eq_dist_midpoint := @_root_.viviani_infDist_eq_dist_midpoint_path



/--
[viviani_equal_altitudes](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Euclidean/Viviani.lean)
-/
@[path]
private lemma viviani_equal_altitudes_path
  (A B C : EuclideanSpace ℝ (Fin 2))
  (hABBC : dist A B = dist B C) (hBCCA : dist B C = dist C A) :
  Metric.infDist B ↑(affineSpan ℝ {C, A}) =
    Metric.infDist A ↑(affineSpan ℝ {B, C}) ∧
    Metric.infDist C ↑(affineSpan ℝ {A, B}) =
      Metric.infDist A ↑(affineSpan ℝ {B, C}) := by
  have hBC : dist B C = dist A B := hABBC.symm
  have hCA : dist C A = dist A B := hBCCA.symm.trans hBC
  have hAC : dist A C = dist A B := (dist_comm A C).trans hCA
  have hBA : dist B A = dist A B := dist_comm B A
  have hCB : dist C B = dist A B := (dist_comm C B).trans hBC
  have hA := viviani_infDist_eq_dist_midpoint_path A B C hAC.symm
  have hB := viviani_infDist_eq_dist_midpoint_path B C A (hBC.trans hBA.symm)
  have hC := viviani_infDist_eq_dist_midpoint_path C A B (hCA.trans hCB.symm)
  have ha :=
    EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq A B C
  have hb :=
    EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq B C A
  have hc :=
    EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq C A B
  rw [hAC, hBC] at ha
  rw [hBC, hBA, hCA] at hb
  rw [hCA, hCB] at hc
  have hmidB : dist B (midpoint ℝ C A) = dist A (midpoint ℝ B C) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    linarith
  have hmidC : dist C (midpoint ℝ A B) = dist A (midpoint ℝ B C) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    linarith
  exact ⟨hB.trans (hmidB.trans hA.symm), hC.trans (hmidC.trans hA.symm)⟩


/--
[viviani_equal_altitudes](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Euclidean/Viviani.lean)
-/
public abbrev MetaMathlibExt.viviani_equal_altitudes := @_root_.viviani_equal_altitudes_path



/--
[viviani_face_sets](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Euclidean/Viviani.lean)
-/
@[path]
private lemma viviani_face_sets_path {X : Type*} (A B C : X) :
  (![A, B, C] : Fin 3 → X) '' ({0}ᶜ : Set (Fin 3)) = {B, C} ∧
    (![A, B, C] : Fin 3 → X) '' ({1}ᶜ : Set (Fin 3)) = {C, A} ∧
    (![A, B, C] : Fin 3 → X) '' ({2}ᶜ : Set (Fin 3)) = {A, B} := by
  constructor
  · ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i <;> simp_all
    · intro hx
      obtain rfl | rfl := hx
      · exact ⟨1, by simp, by simp⟩
      · exact ⟨2, by simp, by simp⟩
  constructor
  · ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i <;> simp_all
    · intro hx
      obtain rfl | rfl := hx
      · exact ⟨2, by simp, by simp⟩
      · exact ⟨0, by simp, by simp⟩
  · ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i <;> simp_all
    · intro hx
      obtain rfl | rfl := hx
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨1, by simp, by simp⟩


/--
[viviani_face_sets](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Euclidean/Viviani.lean)
-/
public abbrev MetaMathlibExt.viviani_face_sets := @_root_.viviani_face_sets_path



/--
[viviani_infDist_face_eq_weight_mul_height](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Euclidean/Viviani.lean)
-/
@[path]
private lemma viviani_infDist_face_eq_weight_mul_height_path
  (s : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
  (P : EuclideanSpace ℝ (Fin 2)) (w : Fin 3 → ℝ)
  (hw : ∑ i, w i = 1) (hP : Finset.univ.affineCombination ℝ s.points w = P)
  (i : Fin 3) (hwi : 0 ≤ w i) :
  Metric.infDist P ↑(affineSpan ℝ (s.points '' {i}ᶜ)) = w i * s.height i := by
  have hpSpan : P ∈ affineSpan ℝ (Set.range s.points) := by
    rw [← hP]
    exact affineCombination_mem_affineSpan_of_nonempty hw _
  have hsigned : s.signedInfDist i P = w i * s.height i := by
    rw [← hP]
    simpa [Affine.Simplex.height, Affine.Simplex.altitudeFoot, dist_eq_norm_vsub] using
      s.signedInfDist_affineCombination i hw
  have habs := s.abs_signedInfDist_eq_dist_of_mem_affineSpan_range i hpSpan
  have hproj :
    dist P ((s.faceOpposite i).orthogonalProjectionSpan P) =
      Metric.infDist P ↑(affineSpan ℝ (s.points '' {i}ᶜ)) := by
    simpa only [Affine.Simplex.orthogonalProjectionSpan, s.range_faceOpposite_points] using
      EuclideanGeometry.dist_orthogonalProjection_eq_infDist
        (affineSpan ℝ (Set.range (s.faceOpposite i).points)) P
  calc
    Metric.infDist P ↑(affineSpan ℝ (s.points '' {i}ᶜ)) =
      dist P ((s.faceOpposite i).orthogonalProjectionSpan P) := hproj.symm
    _ = |s.signedInfDist i P| := habs.symm
    _ = w i * s.height i := by
      rw [hsigned, abs_of_nonneg (mul_nonneg hwi (s.height_pos i).le)]


/--
[viviani_infDist_face_eq_weight_mul_height](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Euclidean/Viviani.lean)
-/
public abbrev MetaMathlibExt.viviani_infDist_face_eq_weight_mul_height := @_root_.viviani_infDist_face_eq_weight_mul_height_path



/--
[viviani_infDist_vertex_face_eq_height](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Euclidean/Viviani.lean)
-/
@[path]
private lemma viviani_infDist_vertex_face_eq_height_path
  (s : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
  Metric.infDist (s.points i) ↑(affineSpan ℝ (s.points '' {i}ᶜ)) = s.height i := by
  rw [Affine.Simplex.height, Affine.Simplex.altitudeFoot,
    Affine.Simplex.orthogonalProjectionSpan]
  symm
  simpa only [s.range_faceOpposite_points] using
    EuclideanGeometry.dist_orthogonalProjection_eq_infDist
      (affineSpan ℝ (Set.range (s.faceOpposite i).points)) (s.points i)


/--
[viviani_infDist_vertex_face_eq_height](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Euclidean/Viviani.lean)
-/
public abbrev MetaMathlibExt.viviani_infDist_vertex_face_eq_height := @_root_.viviani_infDist_vertex_face_eq_height_path



/--
[viviani_general](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Euclidean/Viviani.lean)
-/
@[path]
private lemma viviani_general_path
  :
-- imply
  ∀ (A B C P : EuclideanSpace ℝ (Fin 2)),
    dist A B = dist B C → dist B C = dist C A →
    P ∈ interior (convexHull ℝ {A, B, C}) →
    Metric.infDist P ↑(affineSpan ℝ {A, B}) +
    Metric.infDist P ↑(affineSpan ℝ {B, C}) +
    Metric.infDist P ↑(affineSpan ℝ {C, A}) =
    Metric.infDist A ↑(affineSpan ℝ {B, C}) := by
-- proof
  rintro A B C P hABBC hBCCA hP
  let s : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨![A, B, C], viviani_affineIndependent_path A B C P hP⟩
  have hsRange : Set.range s.points = {A, B, C} := by
    exact main A B C
  have hsSpan : affineSpan ℝ (Set.range s.points) = ⊤ := by
    rw [hsRange]
    exact affineSpan_eq_top_of_nonempty_interior ⟨P, hP⟩
  let b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨s.points, s.independent, hsSpan⟩
  let w : Fin 3 → ℝ := fun i ↦ b.coord i P
  have hw : ∑ i, w i = 1 := b.sum_coord_apply_eq_one P
  have hcomb : Finset.univ.affineCombination ℝ s.points w = P := by
    exact b.affineCombination_coord_eq_self P
  have hPb : P ∈ interior (convexHull ℝ (Set.range b)) := by
    change P ∈ interior (convexHull ℝ (Set.range s.points))
    simpa only [hsRange] using hP
  have hcoord : ∀ i, 0 < w i := by
    rw [b.interior_convexHull] at hPb
    change ∀ i, 0 < b.coord i P at hPb
    simpa only [w] using hPb
  have hfaces := viviani_face_sets_path A B C
  have hface0 : s.points '' ({0}ᶜ : Set (Fin 3)) = {B, C} := hfaces.1
  have hface1 : s.points '' ({1}ᶜ : Set (Fin 3)) = {C, A} := hfaces.2.1
  have hface2 : s.points '' ({2}ᶜ : Set (Fin 3)) = {A, B} := hfaces.2.2
  have hd0 :=
    viviani_infDist_face_eq_weight_mul_height_path s P w hw hcomb 0 (hcoord 0).le
  have hd1 :=
    viviani_infDist_face_eq_weight_mul_height_path s P w hw hcomb 1 (hcoord 1).le
  have hd2 :=
    viviani_infDist_face_eq_weight_mul_height_path s P w hw hcomb 2 (hcoord 2).le
  rw [hface0] at hd0
  rw [hface1] at hd1
  rw [hface2] at hd2
  have hv0 : Metric.infDist A ↑(affineSpan ℝ {B, C}) = s.height 0 := by
    simpa only [show s.points 0 = A by rfl, hface0] using
      viviani_infDist_vertex_face_eq_height_path s 0
  have hv1 : Metric.infDist B ↑(affineSpan ℝ {C, A}) = s.height 1 := by
    simpa only [show s.points 1 = B by rfl, hface1] using
      viviani_infDist_vertex_face_eq_height_path s 1
  have hv2 : Metric.infDist C ↑(affineSpan ℝ {A, B}) = s.height 2 := by
    simpa only [show s.points 2 = C by rfl, hface2] using
      viviani_infDist_vertex_face_eq_height_path s 2
  have halt := viviani_equal_altitudes_path A B C hABBC hBCCA
  have hh1 : s.height 1 = s.height 0 := hv1.symm.trans (halt.1.trans hv0)
  have hh2 : s.height 2 = s.height 0 := hv2.symm.trans (halt.2.trans hv0)
  have hwsum : w 0 + w 1 + w 2 = 1 := by
    simpa only [Fin.sum_univ_three] using hw
  rw [hd2, hd0, hd1, hv0, hh1, hh2]
  calc
    w 2 * s.height 0 + w 0 * s.height 0 + w 1 * s.height 0 =
      (w 0 + w 1 + w 2) * s.height 0 := by ring
    _ = s.height 0 := by rw [hwsum, one_mul]


/--
[viviani_general](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Euclidean/Viviani.lean)
-/
public abbrev MetaMathlibExt.viviani_general := @_root_.viviani_general_path



/--
[viviani](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Euclidean/Viviani.lean)
-/
@[path]
private lemma viviani_path
  :
-- imply
  ∀ (A B C P : EuclideanSpace ℝ (Fin 2)),
    dist A B = dist B C → dist B C = dist C A → 0 < dist A B →
    P ∈ interior (convexHull ℝ {A, B, C}) →
    Metric.infDist P ↑(affineSpan ℝ {A, B}) +
    Metric.infDist P ↑(affineSpan ℝ {B, C}) +
    Metric.infDist P ↑(affineSpan ℝ {C, A}) =
    Metric.infDist A ↑(affineSpan ℝ {B, C}) := by
-- proof
  intro A B C P hABBC hBCCA _hpos hP
  exact viviani_general_path A B C P hABBC hBCCA hP


-- created on 2026-10-20
-- updated on 2026-12-30