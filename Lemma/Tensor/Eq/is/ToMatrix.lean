import Lemma.Tensor.Eq.is.All_EqGetS
import Instance.LinearAlgebra.Matrix.Dense
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Eq.is.ToMatrix)
- [comm](?lemma=Tensor.Eq.is.ToMatrix)
- [mp](?lemma=Tensor.Eq.is.ToMatrix)
- [mpr](?lemma=Tensor.Eq.is.ToMatrix)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (A B : Tensor α [m, n]) :
-- imply
  A = B ↔ A.toMatrix = B.toMatrix := by
-- proof
  constructor
  ·
    intro h
    apply congrArg Tensor.toMatrix h
  ·
    intro h
    apply Tensor.Eq.of.All_EqGetS.fin
    intro i
    apply Tensor.Eq.of.All_EqGetS.fin
    intro j
    apply congrFun (congrFun h i) j


-- created on 2026-09-05
