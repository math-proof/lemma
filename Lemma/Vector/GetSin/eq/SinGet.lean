import Instance.Data.Vector.Functions


/--
attribute generated:
- [path](?lemma=Vector.GetSin.eq.SinGet)
- [fin](?lemma=Vector.GetSin.eq.SinGet)
- [comm](?lemma=Vector.GetSin.eq.SinGet)
- [fin.comm](?lemma=Vector.GetSin.eq.SinGet)
-/
@[path, fin, comm, fin.comm]
private lemma main
  [Sin α]
-- given
  (x : List.Vector α n)
  (i : Fin n) :
-- imply
  x.sin[i] = Sin.sin x[i] := by
-- proof
  simp [List.Vector.sin]


-- created on 2026-09-02
