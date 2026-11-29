import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Vector.Head.eq.Get_0)
- [comm](?lemma=Vector.Head.eq.Get_0)
- [fin](?lemma=Vector.Head.eq.Get_0)
- [fin.comm](?lemma=Vector.Head.eq.Get_0)
-/
@[path, comm, fin, fin.comm]
private lemma main
  {n : ℕ}
-- given
  (v : List.Vector α n.succ) :
-- imply
  v.head = v[0] := by
-- proof
  simp [GetElem.getElem]


-- created on 2025-07-11
