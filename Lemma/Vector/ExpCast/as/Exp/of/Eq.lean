import Lemma.Bool.SEq.is.EqCast.of.Eq
import Instance.Data.Fin.Exp
import Instance.Data.Vector.Functions
open Bool Exp


/--
| attributes | lemma |
| :---: | :---: |
| path | [Vector.ExpCast.as.Exp.of.Eq](?lemma=Vector.ExpCast.as.Exp.of.Eq) |
| cast | [Vector.ExpCast.eq.Cast_Exp.of.Eq](?lemma=Vector.ExpCast.as.Exp.of.Eq) |
-/
@[path, cast]
private lemma main
  [Exp α]
-- given
  (h : n = n')
  (x : List.Vector α n) :
-- imply
  exp (cast (congrArg (List.Vector α) h) x) ≃ exp x := by
-- proof
  apply SEq.of.Eq_Cast.Eq
  .
    grind
  .
    assumption

@[path, cast]
private lemma Fun
  [Exp α]
-- given
  (h : n = n')
  (x : Fin n → α) :
-- imply
  exp (cast (congrArg (fun k => Fin k → α) h) x) ≃ exp x := by
-- proof
  apply SEq.of.Eq_Cast.Eq
  .
    grind
  .
    assumption


-- created on 2025-11-29
-- updated on 2026-11-29
