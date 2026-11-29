import Instance.Data.Fin.Fun
import Instance.Data.Vector.Vector


@[path, comm, mp, mpr, fin, fin.comm, fin.mp, fin.mpr]
private lemma main
-- given
  (a b : List.Vector α n) :
-- imply
  a = b ↔ ∀ i : Fin n, a[i] = b[i] := by
-- proof
  aesop

@[path, comm, mp, mpr, Fun]
private lemma Fun
-- given
  (a b : Fin n → α) :
-- imply
  a = b ↔ ∀ i : Fin n, a[i] = b[i] := by
-- proof
  aesop


-- created on 2025-07-11
-- updated on 2026-11-29
