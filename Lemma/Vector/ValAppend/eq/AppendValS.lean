import Initialize.Tactic.Attr.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.TypeStar
import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
import Def.Data.Vector.Basic


/--
attribute generated:
- [path](?lemma=Vector.ValAppend.eq.AppendValS)
- [comm](?lemma=Vector.ValAppend.eq.AppendValS)
-/
@[path, comm]
private lemma main
-- given
  (a : List.Vector α m)
  (b : List.Vector α n) :
-- imply
  (a ++ b).val = a.val ++ b.val := by
-- proof
  simp [HAppend.hAppend]
  cases a
  cases b
  simp [Append.append]

@[path, comm]
private lemma Fun
-- given
  (a : Fin m → α)
  (b : Fin n → α) :
-- imply
  (a ++ b).val = a.val ++ b.val := by
-- proof
  simp only [Function.val]
  change List.ofFn (Fin.append a b) = List.ofFn a ++ List.ofFn b
  rw [List.ofFn_fin_append]


-- created on 2025-05-10
-- updated on 2026-11-29
