import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat


/--
attribute generated:
- [path](?lemma=Tensor.DataCast.as.Data.of.Eq)
- [comm 1](?lemma=Tensor.DataCast.as.Data.of.Eq)
- [cast](?lemma=Tensor.DataCast.as.Data.of.Eq)
-/
@[path, comm 1, cast]
private lemma main
-- given
  (h : s = s')
  (X : Tensor α s) :
-- imply
  (cast (congrArg (Tensor α) h) X).data ≃ X.data := by
-- proof
  aesop

@[path, comm 1, cast]
private lemma ndarray
-- given
  (h : s = s')
  (X : NDArray α s) :
-- imply
  SEq (Vector := fun k => Fin k → α) (cast (congrArg (NDArray α) h) X).data X.data := by
-- proof
  cases h
  exact SEq.rfl _


-- created on 2025-07-24
-- updated on 2026-12-05
