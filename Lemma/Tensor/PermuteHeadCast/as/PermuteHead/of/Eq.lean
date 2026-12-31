import Theorem.SEq.SEq.Type
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.Tensor.Tensor_AppendRotate_1Drop.Nat
import Def.Tensor.Tensor_Swap_SubLength_2Sub_1


/--
attribute generated:
- [path](?lemma=Tensor.PermuteHeadCast.as.PermuteHead.of.Eq)
- [cast](?lemma=Tensor.PermuteHeadCast.eq.Cast_PermuteHead.of.Eq)
-/
@[path, cast]
private lemma main
  {s : List ℕ}
-- given
  (h : s = s')
  (X : Tensor α s)
  (n : ℕ) :
-- imply
  (cast (congrArg (Tensor α) h) X).permuteHead n ≃ X.permuteHead n := by
-- proof
  subst h
  rfl

@[path, cast]
private lemma ndarray
  {s : List ℕ}
-- given
  (h : s = s')
  (X : NDArray α s)
  (n : ℕ) :
-- imply
  (cast (congrArg (NDArray α) h) X).permuteHead n ≃ X.permuteHead n := by
-- proof
  subst h
  rfl


-- created on 2025-10-26
-- updated on 2026-12-11
