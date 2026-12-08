import Def.Function.Type
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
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
  [AddCommMonoid α]
-- given
  (x : Fin m → Fin n → α)
  (i : Fin n) :
-- imply
  x.sum[i] = (fun j : Fin m => x[j][i]).sum := by
-- proof
  simp only [Function.sum, finsum_eq_sum_of_fintype, Finset.sum_apply, GetElem.fin]


-- created on 2025-10-11
-- updated on 2026-11-30
