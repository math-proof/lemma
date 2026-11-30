import Instance.Data.Fin.Trigonometric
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

@[path, Fun, comm, Fun.comm]
private lemma Fun
  [Cos α]
-- given
  (x : Fin n → α)
  (i : Fin n) :
-- imply
  x.cos[i] = Cos.cos x[i] := by
-- proof
  rfl


-- created on 2026-09-02
-- updated on 2026-11-29
