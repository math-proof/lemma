import Theorem.SEq.SEq.Type
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Def.ListNat.SimeqSize_FinProd
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Init.Data.List.Nat.Prod
import Lemma.List.ProdSet.eq.MulProd_Mul_Prod.of.GtLength
import Def.Tensor.Tensor_Set.Nat.FinLength


/--
attribute generated:
- [path](?lemma=Tensor.ResizeCast.as.Resize.of.Eq)
- [cast](?lemma=Tensor.ResizeCast.eq.Cast_Resize.of.Eq)
-/
@[path, cast]
private lemma main
  [Zero α]
  {s : List ℕ}
-- given
  (h_s : s = s')
  (X : Tensor α s)
  (d : Fin s'.length)
  (n : ℕ) :
-- imply
  (cast (congrArg (Tensor α) h_s) X).resize d n ≃ X.resize ⟨d, by grind⟩ n := by
-- proof
  subst h_s
  simp
  rfl

@[path, cast]
private lemma ndarray
  [Zero α]
  {s : List ℕ}
-- given
  (h_s : s = s')
  (X : NDArray α s)
  (d : Fin s'.length)
  (n : ℕ) :
-- imply
  (cast (congrArg (NDArray α) h_s) X).resize d n ≃ X.resize ⟨d, by grind⟩ n := by
-- proof
  subst h_s
  simp
  rfl


-- created on 2026-07-10
-- updated on 2026-12-11
