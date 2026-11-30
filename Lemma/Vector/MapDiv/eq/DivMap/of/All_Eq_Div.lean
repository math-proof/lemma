import Lemma.Vector.GetDiv.eq.DivGet
import Instance.Data.Vector.Vector
open Vector


/--
attribute generated:
- [path](?lemma=Vector.MapDiv.eq.DivMap.of.All_Eq_Div)
- [comm](?lemma=Vector.MapDiv.eq.DivMap.of.All_Eq_Div)
-/
@[path, comm]
private lemma main
  [Div α]
  [Div β]
  {f : α → β}
-- given
  (hf : ∀ a b, f (a / b) = f a / f b)
  (a : List.Vector α n)
  (b : α) :
-- imply
  (a / b).map f = a.map f / f b := by
-- proof
  ext k
  simp [GetDiv.eq.DivGet.fin]
  apply hf

@[path, comm]
private lemma Fun
  [Div α]
  [Div β]
  {f : α → β}
-- given
  (hf : ∀ x y, f (x / y) = f x / f y)
  (a : Fin n → α)
  (b : α) :
-- imply
  (a / b).map f = a.map f / f b := by
-- proof
  ext k
  exact hf a[k] b


-- created on 2026-08-08
-- updated on 2026-11-30
