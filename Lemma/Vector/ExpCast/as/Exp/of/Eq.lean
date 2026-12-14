import Lemma.Bool.SEq.is.EqCast.of.Eq
import Instance.Data.Fin.Exp
import Instance.Data.Vector.Functions
open Bool Exp Fin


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

@[path, cast]
private lemma Fun
  [Exp α]
-- given
  (h : n = n')
  (x : Fin n → α) :
-- imply
  SEq (Vector := fun k => Fin k → _) (exp (cast (congrArg (fun k => Fin k → α) h) x)) (exp x) := by
-- proof
  cases h
  simp [SEq]


-- created on 2025-11-29
-- updated on 2026-12-14
