module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Data.Vector.Basic
public import Instance.Data.Vector.Basic.Arithmetic
public section


@[path]
private lemma Fun
  [Add α]
-- given
  (a b : Fin n → α) :
-- imply
  a + b = a.map₂ HAdd.hAdd b :=
-- proof
  rfl

@[path]
private lemma main
  [Add α]
-- given
  (a b : List.Vector α n) :
-- imply
  a + b = a.map₂ HAdd.hAdd b :=
-- proof
  rfl


-- created on 2025-06-22
-- updated on 2026-11-29
