module
public import Theorem.List.Permute.eq.Ite
public import Lemma.List.Slice.eq.Nil
public import Initialize.Tactic.Attr.Basic
open List
public section


/--
attribute generated:
- [path](?lemma=List.EqPermute)
- [comm](?lemma=List.EqPermute)
-/
@[path, comm]
private lemma main
  {s : List α}
-- given
  (i : Fin s.length) :
-- imply
  s.permute i 0 = s := by
-- proof
  rw [Permute.eq.Ite]
  simp
  rw [Slice.eq.Nil]
  simp


-- created on 2025-06-16
-- updated on 2026-11-29
