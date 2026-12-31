import Theorem.SEq.SEq.Type
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.SEq
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons


/--
attribute generated:
- [path](?lemma=Tensor.MapCast.as.Map.of.Eq)
- [comm 1](?lemma=Tensor.Map.as.MapCast.of.Eq)
- [cast](?lemma=Tensor.MapCast.eq.Cast_Map.of.Eq)
-/
@[path, comm 1, cast, cast.comm]
private lemma main
-- given
  (h_s : s = s')
  (X : Tensor α s)
  (f : α → β) :
-- imply
  (cast (congrArg (Tensor α) h_s) X).map f ≃ X.map f := by
-- proof
  aesop

@[path, comm 1, cast, cast.comm]
private lemma ndarray
-- given
  (h_s : s = s')
  (X : NDArray α s)
  (f : α → β) :
-- imply
  (cast (congrArg (NDArray α) h_s) X).map f ≃ X.map f := by
-- proof
  subst h_s
  rfl


-- created on 2026-08-07
-- updated on 2026-12-10
