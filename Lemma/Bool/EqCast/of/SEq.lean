import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.EqCast.of.SEq)
- [comm 1](?lemma=Bool.EqCast.of.SEq)
-/
@[path, comm 1]
private lemma main
  {Vector : α → Sort v}
  {a : Vector n}
  {b : Vector m}
-- given
  (h : a ≃ b) :
-- imply
  cast (congrArg Vector h.left) a = b :=
-- proof
  match h with
  | ⟨Eq.refl _, h⟩ => h.eq


-- created on 2025-07-25
