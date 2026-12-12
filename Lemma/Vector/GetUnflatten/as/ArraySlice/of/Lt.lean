import Lemma.Vector.GetUnflatten.as.ArraySlice
open Vector


/--
attribute generated:
- [path](?lemma=Vector.GetUnflatten.as.ArraySlice.of.Lt)
- [cast](?lemma=Vector.GetUnflatten.eq.Cast_ArraySlice.of.Lt)
-/
@[path, cast]
private lemma main
-- given
  (h : i < m)
  (v : List.Vector α (m * n)) :
-- imply
  v.unflatten[i] ≃ v.array_slice (i * n) n := by
-- proof
  have := GetUnflatten.as.ArraySlice v ⟨i, h⟩
  aesop

@[path, cast]
private lemma Fun
-- given
  (h : i < m)
  (v : Fin (m * n) → α) :
-- imply
  SEq (Vector := fun k => Fin k → α) v.unflatten[i] (v.array_slice (i * n) n) := by
-- proof
  have := GetUnflatten.as.ArraySlice.fun v ⟨i, h⟩
  aesop


-- created on 2025-05-31
-- updated on 2026-12-12
