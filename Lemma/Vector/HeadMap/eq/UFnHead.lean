import Lemma.Vector.GetMap.eq.UFnGet
import Lemma.Vector.Head.eq.Get_0
open Vector


@[path]
private lemma main
  {n : ℕ}
-- given
  (v : List.Vector α n.succ)
  (f : α → β) :
-- imply
  (v.map f).head = f v.head := by
-- proof
  simp only [Head.eq.Get_0.fin]
  apply GetMap.eq.UFnGet.fin

@[path]
private lemma Fun
  {n : ℕ}
-- given
  (v : Fin n.succ → α)
  (f : α → β) :
-- imply
  (v.map f).head = f v.head :=
-- proof
  rfl


-- created on 2026-08-27
-- updated on 2026-11-30
