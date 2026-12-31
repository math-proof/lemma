import Theorem.SEq.SEq.Type
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Init.Data.List.Nat.Prod
import Def.Tensor.Tensor_EraseIdx.Nat


/--
attribute generated:
- [path](?lemma=Tensor.SumCast.as.Sum.of.Eq)
- [cast](?lemma=Tensor.SumCast.eq.Cast_Sum.of.Eq)
-/
@[path, cast]
private lemma main
  [Add α] [Zero α]
-- given
  (h : s = s')
  (X : Tensor α s)
  (i : ℕ) :
-- imply
  (cast (congrArg (Tensor α) h) X).sum i ≃ X.sum i := by
-- proof
  subst h
  rfl

@[path, cast]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (h : s = s')
  (X : NDArray α s)
  (i : ℕ) :
-- imply
  SEq (Vector := fun shape => NDArray α shape)
    ((cast (congrArg (NDArray α) h) X).sum i) (X.sum i) := by
-- proof
  subst h
  rfl


-- created on 2025-10-31
-- updated on 2026-12-11
