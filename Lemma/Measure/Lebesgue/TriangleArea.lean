module
import Initialize.Tactic.Attr.Basic
import Theorem.MeasureTheory.Measure.Lebesgue.TriangleArea.Part3
open MeasureTheory Set MetaMathlibExt


local notation "euclideanPlaneBasis" => EuclideanSpace.basisFun (Fin 2) ℝ

/--
[standardTriangle_isCompact](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/MeasureTheory/Measure/Lebesgue/TriangleArea.lean)
-/
@[path]
private lemma main :
-- imply
  IsCompact standardTriangle :=
-- proof
  MetaMathlibExt.standardTriangle_isCompact_aux

public alias Measure.Lebesgue.TriangleArea.standardTriangle_isCompact := main

/--
[standardTriangle_measurableSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/MeasureTheory/Measure/Lebesgue/TriangleArea.lean)
-/
@[path]
private lemma standardTriangle_measurableSet :
-- imply
  MeasurableSet standardTriangle :=
-- proof
  MetaMathlibExt.standardTriangle_measurableSet_aux

/--
[measurePreserving_reflect](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/MeasureTheory/Measure/Lebesgue/TriangleArea.lean)
-/
@[path]
private lemma measurePreserving_reflect :
-- imply
  MeasurePreserving reflect volume volume :=
-- proof
  MetaMathlibExt.measurePreserving_reflect_aux

/--
[unitSquare_eq_parallelepiped](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/MeasureTheory/Measure/Lebesgue/TriangleArea.lean)
-/
@[path]
private lemma unitSquare_eq_parallelepiped :
-- imply
  {x : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ 1} =
    parallelepiped euclideanPlaneBasis := by
-- proof
  rw [show parallelepiped euclideanPlaneBasis =
    parallelepiped (euclideanPlaneBasis).toBasis from rfl,
    parallelepiped_basis_eq]
  ext x
  simp

/--
[volume_unitSquare](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/MeasureTheory/Measure/Lebesgue/TriangleArea.lean)
-/
private lemma volume_unitSquare :
-- imply
  volume {x : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ 1} = 1 := by
-- proof
  simpa only [unitSquare_eq_parallelepiped] using
    (euclideanPlaneBasis).volume_parallelepiped

public alias _root_.MeasureTheory.volume_unitSquare := volume_unitSquare

/--
[_root_.MeasureTheory.toReal_volume_convexHull_triangle](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/MeasureTheory/Measure/Lebesgue/TriangleArea.lean)
-/
@[path]
private lemma MeasureTheory_toReal_volume_convexHull_triangle_eq
  {a b c : EuclideanSpace ℝ (Fin 2)} :
-- imply
  (volume (convexHull ℝ
    ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))).toReal =
    |(b - a).ofLp 0 * (c - a).ofLp 1 - (b - a).ofLp 1 * (c - a).ofLp 0| / 2 := by
-- proof
  apply MeasureTheory.toReal_volume_convexHull_triangle a b c

/--
[_root_.MeasureTheory.volume_unitSquare](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/MeasureTheory/Measure/Lebesgue/TriangleArea.lean)
-/
@[path]
private lemma MeasureTheory_volume_unitSquare_eq :
-- imply
  volume {x : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ 1} = 1 := by
-- proof
  apply MeasureTheory.volume_unitSquare


-- created on 2026-10-20
-- updated on 2026-10-26
