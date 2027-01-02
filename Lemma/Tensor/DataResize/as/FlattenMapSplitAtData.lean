import Lemma.Bool.SEq.is.EqCast.of.Eq
import Def.ListNat.SimeqSize_FinProd
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Init.Data.List.Nat.Prod
import Lemma.List.ProdSet.eq.MulProd_Mul_Prod.of.GtLength
import Def.Tensor.Tensor_Set.Nat.FinLength
open List Bool Fin


/--
attribute generated:
- [path](?lemma=Tensor.DataResize.as.FlattenMapSplitAtData)
- [cast](?lemma=Tensor.DataResize.eq.Cast_FlattenMapSplitAtData)
-/
@[path, cast]
private lemma main
  [Zero α]
  {s : List ℕ}
-- given
  (X : Tensor α s)
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X.resize d n).data ≃ ((X.data.splitAt d).map (·.resize (n * (s.drop d.succ).prod))).flatten := by
-- proof
  apply SEq.of.Eq_Cast.Eq
  simp [Tensor.resize]
  simp [ProdSet.eq.MulProd_Mul_Prod.of.GtLength d.isLt]

@[path, cast]
private lemma ndarray
  [Zero α]
  {s : List ℕ}
-- given
  (X : NDArray α s)
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  SEq (Vector := fun k => Fin k → α)
    (X.resize d n).data
    ((Function.splitAt X.data d).map (·.resize (n * (s.drop d.succ).prod))).flatten := by
-- proof
  apply SEq.of.Eq_Cast.Eq
  ·
    simp [NDArray.resize]
    rfl
  ·
    simp [ProdSet.eq.MulProd_Mul_Prod.of.GtLength d.isLt]


-- created on 2026-07-13
-- updated on 2026-12-28
