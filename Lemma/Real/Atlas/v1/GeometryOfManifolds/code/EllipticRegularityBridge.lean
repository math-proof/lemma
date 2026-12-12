module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.GeometryOfManifolds.code.EllipticRegularityBridge.Part2
open EllipticRegularityBridge


/--
[isSmoothForm_iff_contMDiff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/EllipticRegularityBridge.lean)
-/
@[path]
private lemma main
  {n k : ℕ}
  {ξ : DiffForm n k} :
-- imply
  IsSmoothForm ξ ↔ ContMDiff (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) (modelWithCornersSelf ℝ (ContinuousAlternatingMap ℝ (EuclideanSpace ℝ (Fin n)) ℝ (Fin k))) ⊤ ξ :=
-- proof
  contMDiff_iff_contDiff.symm

/--
[IsSmoothForm.toContMDiff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/EllipticRegularityBridge.lean)
-/
@[path]
private lemma toContMDiff
  {n k : ℕ}
  {ξ : DiffForm n k}
-- given
  (h : IsSmoothForm ξ) :
-- imply
  ContMDiff (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) (modelWithCornersSelf ℝ (ContinuousAlternatingMap ℝ (EuclideanSpace ℝ (Fin n)) ℝ (Fin k))) ⊤ ξ :=
-- proof
  (main (ξ := ξ)).mp h

/--
[IsSmoothForm.ofContMDiff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/EllipticRegularityBridge.lean)
-/
@[path]
private lemma ofContMDiff
  {n k : ℕ}
  {ξ : DiffForm n k}
-- given
  (h : ContMDiff (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) (modelWithCornersSelf ℝ (ContinuousAlternatingMap ℝ (EuclideanSpace ℝ (Fin n)) ℝ (Fin k))) ⊤ ξ) :
-- imply
  IsSmoothForm ξ :=
-- proof
  (main (ξ := ξ)).mpr h

-- Bridge: $H^0$-Sobolev regularity coincides with membership in $L^2$ under a finite measure.


-- created on 2026-10-23
-- updated on 2026-12-12
