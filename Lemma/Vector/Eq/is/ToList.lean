import Instance.Data.Vector.Vector
import Lemma.Vector.Eq.of.Val
open Vector


/--
attribute generated:
- [path](?lemma=Vector.Eq.is.ToList)
- [comm](?lemma=Vector.Eq.is.ToList)
- [mp](?lemma=Vector.Eq.is.ToList)
- [mpr](?lemma=Vector.Eq.is.ToList)
-/
@[path, comm, mp, mpr]
private lemma main
  {a b : List.Vector α n} :
-- imply
  a = b ↔ a.toList = b.toList := by
-- proof
  constructor
  ·
    intro h
    rw [h]
  ·
    intro h
    simp [List.Vector.toList] at h
    apply Eq.of.Val h

@[path, comm, mp, mpr]
private lemma Fun
  {a b : Fin n → α} :
-- imply
  a = b ↔ a.val = b.val := by
-- proof
  constructor
  ·
    intro h
    rw [h]
  ·
    intro h
    simpa [Function.val] using h


-- created on 2025-05-11
-- updated on 2026-11-29
