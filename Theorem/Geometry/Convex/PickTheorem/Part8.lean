module
import all Def.Geometry.Convex.PickTheorem.Part7
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Instances.ZMultiples
public import Def.Geometry.Convex.PickTheorem.Part7


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Convex/PickTheorem.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
/-!
# Pick's theorem for convex lattice polygons

This file proves Pick's area formula for full-dimensional convex hulls of finite sets of points in
the standard integer lattice. It also supplies the corresponding lattice-triangle theorem.
-/
namespace MetaMathlibExt

open Filter MeasureTheory

open scoped Pointwise

theorem pick_mem_diagonal_iff (u v : Fin 2 → ℤ) (h : pickDet u v ≠ 0)
  (x : Fin 2 → ℝ) :
  x ∈ pickDiagonal u v h ↔
    (pickBasis u v h).repr x 0 + (pickBasis u v h).repr x 1 = 1 := by
  rw [pickDiagonal, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub,
    Module.Basis.sumCoords_self_apply, sub_eq_zero]
  classical
  simp [Fin.sum_univ_two]

theorem pick_diagonal_ne_top (u v : Fin 2 → ℤ) (h : pickDet u v ≠ 0) :
  pickDiagonal u v h ≠ ⊤ := by
  intro htop
  have hz : (0 : Fin 2 → ℝ) ∈ pickDiagonal u v h := by rw [htop]; trivial
  rw [pick_mem_diagonal_iff] at hz
  simp at hz

theorem pick_triangle_isCompact (u v : Fin 2 → ℤ) (h : pickDet u v ≠ 0) :
  IsCompact (pickTriangle u v h) :=
(Set.finite_range (pickAffineBasis u v h)).isCompact_convexHull ℝ

theorem pick_triangle_measurableSet (u v : Fin 2 → ℤ) (h : pickDet u v ≠ 0) :
  MeasurableSet (pickTriangle u v h) :=
  (pick_triangle_isCompact u v h).isClosed.measurableSet

theorem pick_measurePreserving_neg :
  MeasurePreserving (fun x : Fin 2 → ℝ ↦ -x) volume volume := by
  have hdet : (-1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [Matrix.det_neg]
    norm_num
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi
    (M := (-1 : Matrix (Fin 2) (Fin 2) ℝ)) (by simp [hdet])
  rw [hdet] at hmap
  norm_num at hmap
  refine ⟨measurable_neg, ?_⟩
  convert hmap using 1
  ext x i
  rfl

theorem pick_measurePreserving_reflect (u v : Fin 2 → ℤ) (h : pickDet u v ≠ 0) :
  MeasurePreserving (pickReflect u v h) volume volume := by
  change MeasurePreserving
    ((fun x : Fin 2 → ℝ ↦ pickBasis u v h 0 + pickBasis u v h 1 + x) ∘ fun x ↦ -x)
      volume volume
  exact (measurePreserving_add_left volume (pickBasis u v h 0 + pickBasis u v h 1)).comp
    pick_measurePreserving_neg

theorem pick_reflect_image_eq_preimage (u v : Fin 2 → ℤ)
  (h : pickDet u v ≠ 0) :
  pickReflect u v h '' pickTriangle u v h = pickReflect u v h ⁻¹' pickTriangle u v h := by
  ext x
  exact pick_mem_reflect_image_iff u v h x

theorem pick_reflected_triangle_measurableSet (u v : Fin 2 → ℤ)
  (h : pickDet u v ≠ 0) : MeasurableSet (pickReflect u v h '' pickTriangle u v h) := by
  rw [pick_reflect_image_eq_preimage]
  exact (pick_triangle_measurableSet u v h).preimage
    (pick_measurePreserving_reflect u v h).measurable

theorem pick_volume_reflected_triangle (u v : Fin 2 → ℤ) (h : pickDet u v ≠ 0) :
  volume (pickReflect u v h '' pickTriangle u v h) = volume (pickTriangle u v h) := by
  rw [pick_reflect_image_eq_preimage]
  exact (pick_measurePreserving_reflect u v h).measure_preimage
    (pick_triangle_measurableSet u v h).nullMeasurableSet

theorem pick_triangle_inter_reflect_subset_diagonal (u v : Fin 2 → ℤ)
    (h : pickDet u v ≠ 0) :
    pickTriangle u v h ∩ (pickReflect u v h '' pickTriangle u v h) ⊆ pickDiagonal u v h := by
  rintro x ⟨hx, hrx⟩
  obtain ⟨-, -, hle⟩ := (pick_mem_triangle_iff u v h x).1 hx
  obtain ⟨-, -, hge⟩ := (pick_mem_reflected_triangle_iff u v h x).1 hrx
  exact (pick_mem_diagonal_iff u v h x).2 (le_antisymm hle hge)

theorem pick_volume_triangle_inter_reflect (u v : Fin 2 → ℤ)
    (h : pickDet u v ≠ 0) :
    volume (pickTriangle u v h ∩ (pickReflect u v h '' pickTriangle u v h)) = 0 := by
  exact MeasureTheory.measure_mono_null (pick_triangle_inter_reflect_subset_diagonal u v h)
    (volume.addHaar_affineSubspace (pickDiagonal u v h) (pick_diagonal_ne_top u v h))

theorem pick_two_volume_triangle (u v : Fin 2 → ℤ) (h : pickDet u v ≠ 0) :
    volume (pickTriangle u v h) + volume (pickTriangle u v h) =
      ENNReal.ofReal |(pickDet u v : ℝ)| := by
  calc
    volume (pickTriangle u v h) + volume (pickTriangle u v h) =
        volume (pickTriangle u v h) +
          volume (pickReflect u v h '' pickTriangle u v h) := by
      rw [pick_volume_reflected_triangle]
    _ = volume (pickTriangle u v h ∪ pickReflect u v h '' pickTriangle u v h) := by
      have hunion := measure_union_add_inter (μ := volume) (pickTriangle u v h)
        (pick_reflected_triangle_measurableSet u v h)
      rw [pick_volume_triangle_inter_reflect, add_zero] at hunion
      exact hunion.symm
    _ = volume (parallelepiped (pickBasis u v h)) := by
      rw [pick_parallelepiped_eq_union]
    _ = volume (ZSpan.fundamentalDomain (pickBasis u v h)) := by
      exact (ZSpan.fundamentalDomain_ae_parallelepiped (pickBasis u v h) volume).measure_eq.symm
    _ = ENNReal.ofReal |(pickDet u v : ℝ)| := by
      rw [ZSpan.volume_fundamentalDomain, pick_matrix_of_basis, pick_matrix_det]

theorem pick_volume_triangle (u v : Fin 2 → ℤ) (h : pickDet u v ≠ 0) :
    (volume (pickTriangle u v h)).toReal = |(pickDet u v : ℝ)| / 2 := by
  have hfinite : volume (pickTriangle u v h) ≠ ⊤ :=
    ne_of_lt (pick_triangle_isCompact u v h).measure_lt_top
  have hre := congrArg ENNReal.toReal (pick_two_volume_triangle u v h)
  rw [ENNReal.toReal_add hfinite hfinite, ENNReal.toReal_ofReal (abs_nonneg _)] at hre
  linarith

end MetaMathlibExt
