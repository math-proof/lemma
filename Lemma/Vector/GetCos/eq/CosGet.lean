import Instance.Data.Vector.Functions


/--
attribute generated:
- [path](?lemma=Vector.GetCos.eq.CosGet)
- [fin](?lemma=Vector.GetCos.eq.CosGet)
- [comm](?lemma=Vector.GetCos.eq.CosGet)
- [fin.comm](?lemma=Vector.GetCos.eq.CosGet)
-/
@[path, fin, comm, fin.comm]
private lemma main
  [Cos α]
-- given
  (x : List.Vector α n)
  (i : Fin n) :
-- imply
  x.cos[i] = Cos.cos x[i] := by
-- proof
  simp [List.Vector.cos]


-- created on 2026-09-02
