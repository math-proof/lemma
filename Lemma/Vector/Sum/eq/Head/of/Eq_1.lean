import Lemma.Vector.Sum.eq.Head
open Vector


@[path]
private lemma main
  [AddZeroClass α]
-- given
  (h : n = 1)
  (v : List.Vector α n) :
-- imply
  v.sum = v[0] := by
-- proof
  subst h
  rw [Get_0.eq.Head]
  apply Sum.eq.Head

@[path]
private lemma Fun
  [AddCommMonoid α]
-- given
  (h : n = 1)
  (v : Fin n → α) :
-- imply
  v.sum = v[0] := by
-- proof
  subst h
  rw [Get_0.eq.Head.fun]
  apply Sum.eq.Head.fun


-- created on 2026-07-22
-- updated on 2026-12-07
