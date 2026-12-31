import Lemma.Nat.EqSub.EqAdd
import Lemma.List.DropPermute.eq.ListGet
open Nat List


@[path]
private lemma main
  {s : List α}
  {i : Fin s.length}
-- given
  (h : i + d = s.length - 1) :
-- imply
  (s.permute i d).drop (i + d) = [s[i]] := by
-- proof
  have h := EqSub.EqAdd.left h
  subst h
  rw [EqAdd_Sub.of.Ge (by omega)]
  apply DropPermute.eq.ListGet


-- created on 2025-10-22
-- updated on 2026-12-31
