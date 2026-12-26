module
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.ProjectionTheory.code.LMWY
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Matrix HomogeneousDynamics


/--
[unipotentU_det](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/LMWY.lean)
-/
@[path]
private lemma main
  {t : ℝ} :
-- imply
  (unipotentU t).det = 1 := by
-- proof
  apply HomogeneousDynamics.unipotentU_det t

/--
[unipotentU_det](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/LMWY.lean)
-/
public abbrev unipotentU_det_eq := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-25
