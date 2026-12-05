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
- [path](?lemma=Bool.SEqCast.of.Eq)
- [comm](?lemma=Bool.SEqCast.of.Eq)
-/
@[path, comm]
private lemma main
  {Vector : α → Sort v}
-- given
  (h : n = n')
  (a : Vector n) :
-- imply
  cast (congrArg Vector h) a ≃ a := by
-- proof
  simp_all [SEq]


-- created on 2025-07-25
