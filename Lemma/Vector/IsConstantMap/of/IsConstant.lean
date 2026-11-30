import Instance.Data.Vector.Basic
import Instance.Data.Fin.Constant
import Def.Data.Vector.Basic
import Instance.Data.Vector.Vector
import Lemma.List.IsConstantMap.of.IsConstant
open List


@[path]
private lemma main
  {s : List.Vector α n}
-- given
  (h : s is constant)
  (f : α → β) :
-- imply
  (s.map f) is constant :=
-- proof
  IsConstantMap.of.IsConstant h f

@[path]
private lemma Fun
  {s : Fin n → α}
-- given
  (h : s is constant)
  (f : α → β) :
-- imply
  (s.map f) is constant := by
-- proof
  intro i j
  exact congrArg f (h i j)


-- created on 2025-10-03
-- updated on 2026-11-29
-- updated on 2026-11-20
