import Def.Data.Vector.Basic
import Def.Function.Type
import Instance.Data.Fin.Fun
import Instance.Data.Vector.Vector
import Lemma.List.Prod.eq.ProdFinLength_Get
open List


/--
attribute generated:
- [path](?lemma=Vector.Prod.eq.Prod_Get)
- [fin](?lemma=Vector.Prod.eq.Prod_Get)
-/
@[path, fin]
private lemma main
  [CommMonoid α]
-- given
  (v : List.Vector α n) :
-- imply
  v.prod = ∏ i : Fin n, v[i] := by
-- proof
  obtain ⟨v, h⟩ := v
  unfold List.Vector.prod
  simp
  rw [Prod.eq.ProdFinLength_Get v]
  congr
  aesop

@[path, Fun]
private lemma Fun
  [CommMonoid α]
-- given
  (v : Fin n → α) :
-- imply
  v.finprod = ∏ i : Fin n, v[i] := by
-- proof
  rw [Function.finprod, finprod_eq_prod_of_fintype]
  simp only [GetElem.fin_fin_apply]


-- created on 2026-09-06
-- updated on 2026-11-30
