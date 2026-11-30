import Lemma.Vector.Sum.eq.SumVal
import Lemma.Vector.ValAppend.eq.AppendValS
open Vector


/--
attribute generated:
- [path](?lemma=Vector.SumAppend.eq.AddSumS)
- [comm](?lemma=Vector.SumAppend.eq.AddSumS)
-/
@[path, comm]
private lemma main
  [AddMonoid α]
-- given
  (a : List.Vector α m)
  (b : List.Vector α n) :
-- imply
  (a ++ b).sum = a.sum + b.sum := by
-- proof
  simp [Sum.eq.SumVal]
  simp [ValAppend.eq.AppendValS]

@[path, comm]
private lemma Fun
  [AddMonoid α]
-- given
  (a : Fin m → α)
  (b : Fin n → α) :
-- imply
  (a ++ b).sumFin = a.sumFin + b.sumFin := by
-- proof
  simp [Sum.eq.SumVal.fun]
  simp [ValAppend.eq.AppendValS.fun]


-- created on 2026-07-22
-- updated on 2026-11-30
