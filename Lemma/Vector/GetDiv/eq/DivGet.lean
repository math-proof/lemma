import Instance.HDiv.Function.Type.Function
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Initialize.Tactic.Attr.Basic
import Instance.Data.Vector.Basic.Arithmetic


/--
attribute generated:
- [path](?lemma=Vector.GetDiv.eq.DivGet)
- [fin](?lemma=Vector.GetDiv.eq.DivGet)
-/
@[path, fin]
private lemma main
  [Div α]
-- given
  (x : List.Vector α n)
  (a : α)
  (i : Fin n) :
-- imply
  (x / a)[i] = x[i] / a := by
-- proof
  simp [HDiv.hDiv]

@[path, Fun]
private lemma Fun
  [Div α]
-- given
  (x : Fin n → α)
  (a : α)
  (i : Fin n) :
-- imply
  (x / a)[i] = x[i] / a := by
-- proof
  rfl


-- created on 2025-09-22
-- updated on 2026-11-29
