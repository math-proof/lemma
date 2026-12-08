import Initialize.Tactic.Attr.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin


/--
attribute generated:
- [path](?lemma=Vector.GetIte.eq.IteGetS)
- [fin](?lemma=Vector.GetIte.eq.IteGetS)
-/
@[path, fin]
private lemma main
  [Decidable p]
-- given
  (a b : List.Vector α n)
  (i : Fin n):
-- imply
  (if p then
    a[i]
  else
    b[i]) = (if p then
    a
  else
    b)[i] := by
-- proof
  split_ifs with h <;> rfl

@[path, Fun]
private lemma Fun
  [Decidable p]
-- given
  (a b : Fin n → α)
  (i : Fin n):
-- imply
  (if p then
    a[i]
  else
    b[i]) = (if p then
    a
  else
    b)[i] := by
-- proof
  split_ifs with h <;> rfl


-- created on 2025-10-09
-- updated on 2026-11-29
