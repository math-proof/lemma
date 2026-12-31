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
- [path](?lemma=Tensor.GetCast.as.Get.of.Eq)
- [fin](?lemma=Tensor.GetCast.as.Get.of.Eq.fin)
- [cast](?lemma=Tensor.GetCast.eq.Cast_Get.of.Eq)
- [cast.fin](?lemma=Tensor.GetCast.eq.Cast_Get.of.Eq.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
-- given
  (h : s = s')
  (v : List.Vector (Tensor α s) n)
  (i : Fin n) :
-- imply
  (cast (congrArg (fun s => List.Vector (Tensor α s) n) h) v)[i] ≃ v[i] := by
-- proof
  aesop

@[path, fin, cast, cast.fin]
private lemma ndarray
-- given
  (h : s = s')
  (v : Fin n → NDArray α s)
  (i : Fin n) :
-- imply
  (cast (congrArg (fun s => Fin n → NDArray α s) h) v) i ≃ v i := by
-- proof
  aesop


-- created on 2025-06-29
-- updated on 2026-12-07
