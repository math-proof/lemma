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
- [path](?lemma=Tensor.PermuteCast.as.Permute.of.Eq)
- [cast](?lemma=Tensor.PermuteCast.eq.Cast_Permute.of.Eq)
-/
@[path, cast]
private lemma main
  {s : List ℕ}
-- given
  (h : s = s')
  (X : Tensor α s)
  (i : Fin s.length)
  (d : ℤ):
-- imply
  (cast (congrArg (Tensor α) h) X).permute ⟨i, by grind⟩ d ≃ X.permute i d := by
-- proof
  aesop

@[path, cast]
private lemma ndarray
  {s : List ℕ}
-- given
  (h : s = s')
  (X : NDArray α s)
  (i : Fin s.length)
  (d : ℤ):
-- imply
  (cast (congrArg (NDArray α) h) X).permute ⟨i, by grind⟩ d ≃ X.permute i d := by
-- proof
  aesop


-- created on 2025-12-01
-- updated on 2026-12-11
