import Def.Data.Vector.Basic
import Instance.Data.Vector.Vector
open Vector


/--
attribute generated:
- [path](?lemma=Vector.MapDiv.eq.DivMapS.of.All_Eq_Div)
- [comm](?lemma=Vector.MapDiv.eq.DivMapS.of.All_Eq_Div)
-/
@[path, comm]
private lemma main
  [Div α]
  [Div β]
  {f : α → β}
-- given
  (hf : ∀ a b, f (a / b) = f a / f b)
  (a b : List.Vector α n) :
-- imply
  (a / b).map f = a.map f / b.map f := by
-- proof
  ext k
  simp [GetDiv.eq.DivGetS.fin]
  apply hf

@[path, comm, Fun]
private lemma Fun
  [Div α]
  [Div β]
  {f : α → β}
-- given
  (hf : ∀ x y, f (x / y) = f x / f y)
  (a b : Fin n → α) :
-- imply
  (a / b).map f = a.map f / b.map f := by
-- proof
  ext k
  simp [Function.map]
  apply hf


-- created on 2026-08-08
-- updated on 2026-11-29
