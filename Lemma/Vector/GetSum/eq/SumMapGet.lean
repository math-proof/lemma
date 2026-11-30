import Instance.Data.Fin.Fun
import Lemma.Vector.EqGet0_0
import Lemma.Vector.GetAdd.eq.AddGetS
import Lemma.Vector.SumCons.eq.Add_Sum
open Vector


/--
attribute generated:
- [path](?lemma=Vector.GetSum.eq.SumMapGet)
- [fin](?lemma=Vector.GetSum.eq.SumMapGet)
- [val](?lemma=Vector.GetSum.eq.SumMapGet)
-/
@[path, fin, val]
private lemma main
  [Add α] [Zero α]
-- given
  (x : List.Vector (List.Vector α n) m)
  (i : Fin n) :
-- imply
  x.sum[i] = (x.map (·[i])).sum := by
-- proof
  induction x using List.Vector.inductionOn with
  | nil =>
    simp [List.Vector.sum]
    apply EqGet0_0
  | cons ih =>
    rw [SumCons.eq.Add_Sum, GetAdd.eq.AddGetS, ih]
    congr 1

@[path, Fun, val]
private lemma Fun
  [Add α] [Zero α]
-- given
  (x : Fin m → Fin n → α)
  (i : Fin n) :
-- imply
  x.sumFin[i] = (fun j => x[j][i]).sumFin := by
-- proof
  induction m with
  | zero =>
    simp [Function.sumFin]
  | succ m ih =>
    have htail := ih (fun k => x[k.succ])
    simp only [Function.sumFin, getElem_fin_fin_apply] at htail
    simp only [Function.sumFin, List.ofFn_succ, List.sum_cons, getElem_fin_fin_apply, Pi.add_apply]
    rw [htail]


-- created on 2025-10-11
-- updated on 2026-11-29
