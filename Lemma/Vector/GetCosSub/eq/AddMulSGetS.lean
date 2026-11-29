import Lemma.Vector.CosSub.eq.AddMulS
open Vector


/--
attribute generated:
- [path](?lemma=Vector.GetCosSub.eq.AddMulSGetS)
- [fin](?lemma=Vector.GetCosSub.eq.AddMulSGetS)
- [comm](?lemma=Vector.GetCosSub.eq.AddMulSGetS)
- [fin.comm](?lemma=Vector.GetCosSub.eq.AddMulSGetS)
-/
@[path, fin, comm, fin.comm]
private lemma main
-- given
  (x y : List.Vector ℝ n)
  (i : Fin n) :
-- imply
  (x - y).cos[i] = x.cos[i] * y.cos[i] + x.sin[i] * y.sin[i] := by
-- proof
  rw [CosSub.eq.AddMulS]
  rw [GetAdd.eq.AddGetS]
  rw [GetMul.eq.MulGetS]
  rw [GetMul.eq.MulGetS]


-- created on 2026-09-02
