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
- [path](?lemma=Bool.SEq.is.Eq)
- [comm](?lemma=Bool.SEq.is.Eq)
- [mp](?lemma=Bool.SEq.is.Eq)
- [mpr](?lemma=Bool.SEq.is.Eq)
-/
@[path, comm, mp, mpr]
private lemma main
  {Vector : α → Sort v}
-- given
  (a b : Vector n) :
-- imply
  a ≃ b ↔ a = b := by
-- proof
  constructor <;>
    intro h
  .
    simp [SEq] at h
    assumption
  .
    rw [h]


-- created on 2025-07-25
