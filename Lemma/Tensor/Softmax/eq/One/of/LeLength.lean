import Lemma.Real.NeExp_0
import Lemma.Tensor.DataExp.eq.ExpData
import Lemma.Tensor.Div.eq.One.of.All_Ne_0
import Lemma.Tensor.EqKeepdimCast.of.LeLength
import Lemma.Tensor.Softmax.eq.DivExp_KeepdimSumExp
import Lemma.Tensor.Sum.as.Sum.of.LeLength
import Lemma.Vector.GetExp.eq.ExpGet
open Tensor Vector Real


/--
attribute generated:
- [path](?lemma=Tensor.Softmax.eq.One.of.LeLength)
- [comm](?lemma=Tensor.One.eq.Softmax.of.LeLength)
-/
@[path, comm]
private lemma main
  [ExpRing α]
  {d : ℕ}
-- given
  (h : s.length ≤ d)
  (X : Tensor α s) :
-- imply
  X.softmax d = 1 := by
-- proof
  rw [Softmax.eq.DivExp_KeepdimSumExp]
  rw [Sum.eq.Cast_Sum.of.LeLength h]
  rw [EqKeepdimCast.of.LeLength h]
  apply @Tensor.Div.eq.One.of.All_Ne_0
  intro i
  rw [DataExp.eq.ExpData]
  rw [GetExp.eq.ExpGet]
  apply Real.NeExp_0

@[path, comm]
private lemma ndarray
  [ExpRing α]
  {d : ℕ}
-- given
  (h : s.length ≤ d)
  (X : NDArray α s) :
-- imply
  X.softmax d = 1 := by
-- proof
  rw [Softmax.eq.DivExp_KeepdimSumExp.ndarray]
  rw [Sum.eq.Cast_Sum.of.LeLength.ndarray h]
  have hk : (cast (congrArg (NDArray α) (List.EqEraseIdx.of.LeLength h).symm) (Exp.exp X)).keepdim = Exp.exp X := by
    simp_all [NDArray.keepdim]
  rw [hk]
  apply @Tensor.Div.eq.One.of.All_Ne_0.ndarray
  intro i
  rw [DataExp.eq.ExpData.ndarray]
  apply Real.NeExp_0


-- created on 2025-11-28
-- updated on 2026-12-21
