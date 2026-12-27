module
public import Initialize.Tactic.Attr.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Def.v1.Atlas.DifferentialGeometry.code.GaussMapDegree.Part4
public import Lemma.Real.Atlas.v1.DifferentialGeometry.code.GaussMapDegree
public import Theorem.Real.Atlas.v1.DifferentialGeometry.code.Hypersurfaces
public import Def.v1.Atlas.DifferentialGeometry.code.Hypersurfaces
public import Def.v1.Atlas.DifferentialGeometry.code.GaussBonnet.Part6
public import Structure.GaussBonnetBoundary.GeodesicTriangleRegion.DiscRegion.EqNumCornersToDiscRegion3.Real.Real.Real.EqTotalGeodesicCurvatureToDiscRegion0.EqExteriorAnglesToDiscRegionCastSymmCorners_eq0SubPiAngle₁.EqExteriorAnglesToDiscRegionCastSymmCorners_eq1SubPiAngle₂.EqExteriorAnglesToDiscRegionCastSymmCorners_eq2SubPiAngle₃
open Finset Real CombinatorialGaussBonnet GaussBonnetBoundary


public abbrev CombinatorialGaussBonnet.combinatorial_gauss_bonnet
  {T : SurfaceTriangulation} :
-- imply
  Finset.univ.sum T.gaussCurvatureComb = 2 * π * (T.eulerCharacteristic : ℝ) := by
-- proof
  unfold SurfaceTriangulation.gaussCurvatureComb
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hangle : Finset.univ.sum (fun v => (T.facesAt v).sum (T.angleAt v)) =
    (Fintype.card T.F : ℝ) * π := by
    have h1 : Finset.univ.sum (fun v => (T.facesAt v).sum (T.angleAt v)) =
      Finset.univ.sum (fun f => (T.verticesOf f).sum (fun v => T.angleAt v f)) := by
      apply Finset.sum_comm'
      intro v f; simp [T.mem_facesAt_iff]
    rw [h1]
    simp only [T.angle_sum_face]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hangle]
  simp only [SurfaceTriangulation.eulerCharacteristic, SurfaceTriangulation.numVertices,
    SurfaceTriangulation.numEdges, SurfaceTriangulation.numFaces]
  have h2E3F : (2 : ℝ) * (Fintype.card T.E : ℝ) = 3 * (Fintype.card T.F : ℝ) := by
    exact_mod_cast T.two_edges_eq_three_faces
  push_cast
  linear_combination π * h2E3F

public abbrev SmoothGaussBonnet.totalGaussianCurvature_eq_degree
  {M : CompactSurface} :
-- imply
  M.totalGaussianCurvature = (M.gaussMapDegree : ℝ) * (4 * Real.pi) :=
-- proof
  M.gaussMapDegree_eq

public abbrev SmoothGaussBonnet.eulerCharacteristic_eq
  {M : CompactSurface} :
-- imply
  M.eulerCharacteristic = M.triangulation.eulerCharacteristic :=
-- proof
  rfl

public abbrev GaussBonnetBoundary.GeodesicTriangleRegion.sum_exterior_eq
  {Δ : GeodesicTriangleRegion} :
-- imply
  Δ.toDiscRegion.sumExteriorAngles = 3 * π - (Δ.angle₁ + Δ.angle₂ + Δ.angle₃) := by
-- proof
  simp only [DiscRegion.sumExteriorAngles]
  have hconv : ∑ i : Fin Δ.toDiscRegion.numCorners, Δ.toDiscRegion.exteriorAngles i =
    ∑ i : Fin 3, Δ.toDiscRegion.exteriorAngles (Fin.cast Δ.corners_eq.symm i) :=
    Fintype.sum_equiv (finCongr Δ.corners_eq) _ _ (fun i => by simp [finCongr, Fin.cast])
  rw [hconv, Fin.sum_univ_three, Δ.ext_angle_0, Δ.ext_angle_1, Δ.ext_angle_2]
  ring


/--
[combinatorial_gauss_bonnet](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/GaussBonnet.lean)
-/
@[path]
private lemma main
  {T : SurfaceTriangulation} :
-- imply
  Finset.univ.sum T.gaussCurvatureComb = 2 * π * (T.eulerCharacteristic : ℝ) :=
-- proof
  CombinatorialGaussBonnet.combinatorial_gauss_bonnet (T := T)

/--
[totalGaussianCurvature_eq_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/GaussBonnet.lean)
-/
@[path]
private lemma totalGaussianCurvature_eq_degree
  {M : CompactSurface} :
-- imply
  M.totalGaussianCurvature = (M.gaussMapDegree : ℝ) * (4 * Real.pi) :=
-- proof
  SmoothGaussBonnet.totalGaussianCurvature_eq_degree (M := M)

/--
[eulerCharacteristic_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/GaussBonnet.lean)
-/
@[path]
private lemma eulerCharacteristic_eq
  {M : CompactSurface} :
-- imply
  M.eulerCharacteristic = M.triangulation.eulerCharacteristic :=
-- proof
  SmoothGaussBonnet.eulerCharacteristic_eq (M := M)

/--
[GeodesicTriangleRegion.sum_exterior_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/GaussBonnet.lean)
-/
@[path]
private lemma sum_exterior_eq
  {Δ : GeodesicTriangleRegion} :
-- imply
  Δ.toDiscRegion.sumExteriorAngles = 3 * π - (Δ.angle₁ + Δ.angle₂ + Δ.angle₃) :=
-- proof
  GaussBonnetBoundary.GeodesicTriangleRegion.sum_exterior_eq (Δ := Δ)


-- created on 2026-10-23
-- updated on 2026-12-13
