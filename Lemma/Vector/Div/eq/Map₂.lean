module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Data.Vector.Basic
public import Instance.Data.Vector.Basic.Arithmetic
public section


@[path]
private lemma main
  [Div α]
-- given
  (a b : List.Vector α n) :
-- imply
  a / b = a.map₂ HDiv.hDiv b :=
-- proof
  rfl

@[path]
private lemma Fun
  [Div α]
-- given
  (a b : Fin n → α) :
-- imply
  a / b = a.map₂ HDiv.hDiv b :=
-- proof
  rfl


-- created on 2025-09-23
-- updated on 2026-11-29
