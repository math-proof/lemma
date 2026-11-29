module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public section


/--
attribute generated:
- [path](?lemma=List.Cons.is.Eq.Eq)
- [comm](?lemma=List.Cons.is.Eq.Eq)
- [mp](?lemma=List.Cons.is.Eq.Eq)
- [mpr](?lemma=List.Cons.is.Eq.Eq)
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
