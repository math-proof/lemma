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
- [path](?lemma=Bool.SEq.is.EqCast.of.Eq)
- [comm](?lemma=Bool.SEq.is.EqCast.of.Eq)
- [mp](?lemma=Bool.SEq.is.EqCast.of.Eq)
- [mpr](?lemma=Bool.SEq.is.EqCast.of.Eq)
- [mp.comm](?lemma=Bool.SEq.is.EqCast.of.Eq)
- [mpr.comm](?lemma=Bool.SEq.is.EqCast.of.Eq)
- [comm.is 1](?lemma=Bool.SEq.is.EqCast.of.Eq)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is 1]
private lemma main
  {Vector : α → Sort v}
  {a : Vector n}
  {b : Vector m}
-- given
  (h : n = m) :
-- imply
  a ≃ b ↔ cast (by congr) a = b:= by
-- proof
  simp [SEq]
  aesop


-- created on 2025-07-25
-- updated on 2026-10-26
