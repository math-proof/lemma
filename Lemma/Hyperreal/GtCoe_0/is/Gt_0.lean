import Def.Analysis.Real.Limits.Basic
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Hyperreal.GtCoe_0.is.Gt_0)
- [comm](?lemma=Hyperreal.GtCoe_0.is.Gt_0)
- [mp](?lemma=Hyperreal.GtCoe_0.is.Gt_0)
- [mpr](?lemma=Hyperreal.GtCoe_0.is.Gt_0)
-/
@[path, comm, mp, mpr]
private lemma main
  {x : ℝ} :
-- imply
  (x : ℝ*) > 0 ↔ x > 0 :=
-- proof
  Hyperreal.coe_pos


-- created on 2026-08-16
