import Instance.Data.Vector.Basic.Arithmetic
import Initialize.Tactic.Attr.Basic
import Instance.HMul.FunctionFin.Type.FunctionFin


@[path]
private lemma main
  [Mul α]
  {x y : List.Vector α n}
-- given
  (h : x = y)
  (a : α) :
-- imply
  x * a = y * a := by
-- proof
  rw [h]

@[path]
private lemma Fun
  [Mul α]
  {x y : Fin n → α}
-- given
  (h : x = y)
  (a : α) :
-- imply
  x * a = y * a := by
-- proof
  rw [h]


-- created on 2025-12-01
-- updated on 2026-11-29
