import Def.Data.Vector.Basic
import Lemma.Vector.Eq.of.Val
open Vector


/--
attribute generated:
- [path](?lemma=Vector.EqCast.of.Val)
- [comm 1](?lemma=Vector.EqCast.of.Val)
-/
@[path, comm 1]
private lemma main
  {a : List.Vector α n}
  {b : List.Vector α m}
-- given
  (h_eq : a.val = b.val) :
-- imply
  cast (congrArg (List.Vector α ) (Eq.of.Val.nat h_eq)) a = b := by
-- proof
  have h_n := Eq.of.Val.nat h_eq
  subst h_n
  apply Eq.of.Val
  simpa using h_eq

@[path, comm 1]
private lemma Fun
  {a : Fin n → α}
  {b : Fin m → α}
-- given
  (h_eq : a.val = b.val) :
-- imply
  cast (congrArg (fun k => Fin k → α) (Eq.of.Val.fun_nat h_eq)) a = b := by
-- proof
  have h_n := Eq.of.Val.fun_nat h_eq
  subst h_n
  exact Eq.of.Val.fun (a := a) (b := b) (by simpa [Function.val] using h_eq)


-- created on 2025-05-23
-- updated on 2026-11-29
