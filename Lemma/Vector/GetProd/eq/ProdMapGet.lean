import Def.Function.Type
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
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
  [CommMonoid α]
-- given
  (x : Fin m → Fin n → α)
  (i : Fin n) :
-- imply
  x.finprod[i] = (fun j : Fin m => x[j][i]).finprod := by
-- proof
  rw [Function.finprod, Function.finprod, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  simp only [GetElem.fin]
  rw [Finset.prod_apply]


-- created on 2026-09-06
-- updated on 2026-11-30
