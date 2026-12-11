import Instance.HDiv.Function.Type.Function
import Initialize.Tactic.Attr.Basic
import Instance.Data.Vector.Basic.Arithmetic


@[path]
private lemma main
  [Div α]
-- given
  (h : n = n')
  (a b : List.Vector α n) :
-- imply
  have h := congrArg (List.Vector α) h
  cast h (a / b) = cast h a / cast h b := by
-- proof
  aesop

@[path]
private lemma Fun
  [Div α]
-- given
  (h : n = n')
  (a b : Fin n → α) :
-- imply
  have h := congrArg (fun k => Fin k → α) h
  cast h (a / b) = cast h a / cast h b := by
-- proof
  aesop

@[path]
private lemma scalar
  [Div α]
-- given
  (h : n = n')
  (a : List.Vector α n)
  (c : α) :
-- imply
  have h := congrArg (List.Vector α) h
  cast h (a / c) = cast h a / c := by
-- proof
  aesop

@[path]
private lemma Fun_scalar
  [Div α]
-- given
  (h : n = n')
  (a : Fin n → α)
  (c : α) :
-- imply
  have h := congrArg (fun k => Fin k → α) h
  cast h (a / c) = cast h a / c := by
-- proof
  aesop


-- created on 2025-09-21
-- updated on 2026-11-29
