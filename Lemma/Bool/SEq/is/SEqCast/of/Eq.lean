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
- [path](?lemma=Bool.SEq.is.SEqCast.of.Eq)
- [comm](?lemma=Bool.SEq.is.SEqCast.of.Eq)
- [mp](?lemma=Bool.SEq.is.SEqCast.of.Eq)
- [mpr](?lemma=Bool.SEq.is.SEqCast.of.Eq)
- [mp.comm](?lemma=Bool.SEq.is.SEqCast.of.Eq)
- [mpr.comm](?lemma=Bool.SEq.is.SEqCast.of.Eq)
- [comm.is 1](?lemma=Bool.SEq.is.SEqCast.of.Eq)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is 1]
private lemma main
  {Vector : α → Sort v}
  {a : Vector n_a}
  {b : Vector n_b}
-- given
  (h : n_a = n_b') :
-- imply
  a ≃ b ↔ cast (congrArg Vector h) a ≃ b := by
-- proof
  aesop


-- created on 2025-05-31
-- updated on 2026-10-26
