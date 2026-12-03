import Lemma.Vector.Sub.eq.Sub_Replicate
open Vector


/--
attribute generated:
- [path](?lemma=Vector.GetSub.eq.SubGet)
- [fin](?lemma=Vector.GetSub.eq.SubGet.fin)
-/
@[path, fin]
private lemma main
  [SubNegMonoid α]
-- given
  (x : List.Vector α n)
  (a : α)
  (i : Fin n) :
-- imply
  (x - a)[i] = x[i] - a := by
-- proof
  simp [GetElem.getElem]
  rw [Sub.eq.Sub_Replicate]
  rw [GetSub.eq.SubGetS.fin]
  simp

@[path, Fun]
private lemma Fun
  [SubNegMonoid α]
-- given
  (x : Fin n → α)
  (a : α)
  (i : Fin n) :
-- imply
  (x - a)[i] = x[i] - a := by
-- proof
  rfl


-- created on 2025-12-03
-- updated on 2026-12-03
