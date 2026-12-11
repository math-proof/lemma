import Instance.HMul.FunctionFin.Type.FunctionFin
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Initialize.Tactic.Attr.Basic
import Instance.Data.Vector.Basic.Arithmetic


/--
attribute generated:
- [path](?lemma=Vector.GetMul.eq.MulGet)
- [fin](?lemma=Vector.GetMul.eq.MulGet)
-/
@[path, fin]
private lemma main
  [Mul α]
-- given
  (x : List.Vector α n)
  (a : α)
  (i : Fin n) :
-- imply
  (x * a)[i] = x[i] * a := by
-- proof
  simp [HMul.hMul]

@[path, Fun]
private lemma Fun
  [Mul α]
-- given
  (x : Fin n → α)
  (a : α)
  (i : Fin n) :
-- imply
  (x * a)[i] = x[i] * a := by
-- proof
  rfl


-- created on 2025-09-22
-- updated on 2026-11-29
