import Lemma.Bool.SEq.is.EqCast.of.Eq
import Instance.Data.Fin.Exp
import Instance.Data.Vector.Functions
import Instance.HEqual.FunctionFin.FunctionFin
open Bool Exp


/--
attribute generated:
- [path](?lemma=Vector.ExpCast.as.Exp.of.Eq)
- [cast](?lemma=Vector.ExpCast.eq.Cast_Exp.of.Eq)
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

@[path]
private lemma Fun
  [Exp α]
-- given
  (h : n = n')
  (x : Fin n → α) :
-- imply
  exp (cast (congrArg (fun k => Fin k → α) h) x) ＝ exp x := by
-- proof
  cases h
  exact ⟨rfl, HEq.rfl⟩


-- created on 2025-11-29
-- updated on 2026-12-05
