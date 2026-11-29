import Lemma.Hyperreal.GtCoe_0.is.Gt_0
import Lemma.Tensor.Lt0Map.of.Gt_0.All_GtUFn_0
import Lemma.Vector.GetMap.eq.UFnGet
import Theorem.Analysis.Real.Relational
import Instance.Data.Tensor.Defs.Part3
open Hyperreal Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.GtCoe_0.is.Gt_0)
- [comm](?lemma=Tensor.GtCoe_0.is.Gt_0)
- [mp](?lemma=Tensor.GtCoe_0.is.Gt_0)
- [mpr](?lemma=Tensor.GtCoe_0.is.Gt_0)
-/
@[path, comm, mp, mpr]
private lemma main
  {X : Tensor ℝ s} :
-- imply
  (X : Tensor ℝ* s) > 0 ↔ X > 0 := by
-- proof
  constructor
  ·
    intro h
    rw [gt_iff_lt, Lt.is.LtDataS, EqData0'0, Lt.is.All_Lt] at h ⊢
    intro i
    have hi := h i
    simp [GetElem.getElem, EqGet0_0.fin] at hi ⊢
    rw [← MapData.eq.DataMap] at hi
    rw [GetMap.eq.UFnGet.fin] at hi
    exact Gt_0.of.GtCoe_0 hi
  ·
    intro h
    apply Lt0Map.of.Gt_0.All_GtUFn_0 _ h
    intro a ha
    exact GtCoe_0.of.Gt_0 ha


-- created on 2026-08-16
