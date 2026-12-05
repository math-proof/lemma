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
- [path](?lemma=Bool.SEqCast.of.Eq.Eq)
- [comm 2](?lemma=Bool.SEqCast.of.Eq.Eq)
-/
@[path, comm 2]
private lemma main
  {Vector : α → Sort v}
  {a b : Vector n}
-- given
  (h : n = m)
  (h_eq : a = b) :
-- imply
  cast (congrArg Vector h) a ≃ b := by
-- proof
  aesop


-- created on 2025-10-06
