import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Def.Data.Tensor.Defs.Part4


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


-- created on 2026-04-26
