import Instance.Data.Fin.Fun
import Lemma.List.EqGet__1
import Lemma.Vector.GetMul.eq.MulGetS
import Lemma.Vector.ProdCons.eq.Mul_Prod
open List Vector


/--
attribute generated:
- [path](?lemma=Vector.GetProd.eq.ProdMapGet)
- [fin](?lemma=Vector.GetProd.eq.ProdMapGet)
- [val](?lemma=Vector.GetProd.eq.ProdMapGet)
-/
@[path, fin, val]
private lemma main
  [Mul α] [One α]
-- given
  (x : List.Vector (List.Vector α n) m)
  (i : Fin n) :
-- imply
  x.prod[i] = (x.map (·[i])).prod := by
-- proof
  induction x using List.Vector.inductionOn with
  | nil =>
    simp [List.Vector.prod]
    apply List.EqGet__1
  | cons ih =>
    rw [ProdCons.eq.Mul_Prod, GetMul.eq.MulGetS, ih]
    congr 1

@[path, Fun, val]
private lemma Fun
  [Mul α] [One α]
-- given
  (x : Fin m → Fin n → α)
  (i : Fin n) :
-- imply
  x.prodFin[i] = (fun j => x[j][i]).prodFin := by
-- proof
  induction m with
  | zero =>
    simp [Function.prodFin]
  | succ m ih =>
    have htail := ih (fun k => x[k.succ])
    simp only [Function.prodFin, getElem_fin_fin_apply] at htail
    simp only [Function.prodFin, List.ofFn_succ, List.prod_cons, getElem_fin_fin_apply, Pi.mul_apply]
    rw [htail]


-- created on 2026-09-06
-- updated on 2026-11-30
