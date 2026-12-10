module
public import Def.Function.FunFin.Nat.Type
public import Initialize.Tactic.Attr.Basic
public import Instance.Data.Vector.Basic.Arithmetic


@[path]
private lemma main
  [One α] :
-- imply
  (1 : List.Vector α n) = List.Vector.replicate n 1 :=
-- proof
  rfl

@[path]
private lemma Fun
  [One α] :
-- imply
  (1 : Fin n → α) = Function.replicate n 1 :=
-- proof
  rfl


-- created on 2025-09-22
-- updated on 2026-12-10
