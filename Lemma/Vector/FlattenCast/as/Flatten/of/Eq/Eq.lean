import Def.Data.Vector.Basic
import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Instance.Data.Vector.Vector


/--
attribute generated:
- [path](?lemma=Vector.FlattenCast.as.Flatten.of.Eq.Eq)
- [comm 3](?lemma=Vector.FlattenCast.as.Flatten.of.Eq.Eq)
- [cast](?lemma=Vector.FlattenCast.as.Flatten.of.Eq.Eq)
-/
@[path, comm 3, cast]
private lemma main
-- given
  (h_m : m = m')
  (h_n : n = n')
  (v : List.Vector (List.Vector α n) m) :
-- imply
  (cast (congrArg₂ (fun n m => List.Vector (List.Vector α n) m) h_n h_m) v).flatten ≃ v.flatten := by
-- proof
  subst h_m h_n
  rfl

@[path, comm 3, cast]
private lemma Fun
-- given
  (h_m : m = m')
  (h_n : n = n')
  (v : Fin m → Fin n → α) :
-- imply
  (cast (congrArg₂ (fun n m => Fin m → Fin n → α) h_n h_m) v).flatten ≃ v.flatten := by
-- proof
  subst h_m h_n
  rfl


-- created on 2025-10-17
-- updated on 2026-11-29
