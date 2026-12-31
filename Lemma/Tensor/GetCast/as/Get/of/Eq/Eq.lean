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


@[path, fin, cast.fin]
private lemma left
-- given
  (h_s : s = s')
  (h_m : m = m')
  (v : List.Vector (Tensor α s) m)
  (i : Fin m) :
-- imply
  (cast (congrArg₂ (fun s => List.Vector (Tensor α s)) h_s h_m) v)[i] ≃ v[i] := by
-- proof
  subst h_s h_m
  rfl

@[path, fin, cast.fin]
private lemma ndarray_left
-- given
  (h_s : s = s')
  (h_m : m = m')
  (v : Fin m → NDArray α s)
  (i : Fin m) :
-- imply
  (cast (congrArg₂ (fun s m => Fin m → NDArray α s) h_s h_m) v) (Fin.cast h_m i) ≃ v i := by
-- proof
  subst h_s h_m
  rfl

/--
attribute generated:
- [path](?lemma=Tensor.GetCast.as.Get.of.Eq.Eq)
- [fin](?lemma=Tensor.GetCast.as.Get.of.Eq.Eq.fin)
- [cast.fin](?lemma=Tensor.GetCast.eq.Cast_Get.of.Eq.Eq.fin)
-/
@[path, fin, cast.fin]
private lemma main
-- given
  (h_s : s = s')
  (h_m : m = m')
  (v : List.Vector (Tensor α s) m)
  (i : Fin m') :
-- imply
  (cast (congrArg₂ (fun s => List.Vector (Tensor α s)) h_s h_m) v)[i] ≃ v[i] := by
-- proof
  subst h_s h_m
  rfl

@[path, fin, cast.fin]
private lemma ndarray
-- given
  (h_s : s = s')
  (h_m : m = m')
  (v : Fin m → NDArray α s)
  (i : Fin m') :
-- imply
  (cast (congrArg₂ (fun s m => Fin m → NDArray α s) h_s h_m) v) i ≃ v (Fin.cast h_m.symm i) := by
-- proof
  subst h_s h_m
  rfl


-- created on 2026-04-26
-- updated on 2026-12-07
