module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public section


/--
| attributes | lemma |
| :---: | :---: |
| path | [List.Cons.is.Eq.Eq](?lemma=List.Cons.is.Eq.Eq) |
| comm | [List.Eq.Eq.is.Cons](?lemma=List.Cons.is.Eq.Eq) |
| mp | [List.Eq.Eq.of.Cons](?lemma=List.Cons.is.Eq.Eq) |
| mpr | [List.Cons.of.Eq.Eq](?lemma=List.Cons.is.Eq.Eq) |
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (a b : List α) :
-- imply
  a₀ :: a = b₀ :: b ↔ a₀ = b₀ ∧ a = b := by
-- proof
  aesop


-- created on 2025-10-10
-- updated on 2026-11-29
