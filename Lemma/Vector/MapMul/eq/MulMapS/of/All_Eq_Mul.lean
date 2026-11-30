import Def.Data.Vector.Basic
import Instance.Data.Vector.Vector
open Nat Vector


/--
attribute generated:
- [path](?lemma=Vector.MapMul.eq.MulMapS.of.All_Eq_Mul)
- [comm](?lemma=Vector.MapMul.eq.MulMapS.of.All_Eq_Mul)
-/
@[path, comm]
private lemma main
  [Mul α]
  [Mul β]
  {f : α → β}
-- given
  (hf : ∀ a b, f (a * b) = f a * f b)
  (a b : List.Vector α n) :
-- imply
  (a * b).map f = a.map f * b.map f := by
-- proof
  ext k
  simp [GetMul.eq.MulGetS.fin]
  apply hf

@[path, comm, Fun]
private lemma Fun
  [Mul α]
  [Mul β]
  {f : α → β}
-- given
  (hf : ∀ x y, f (x * y) = f x * f y)
  (a b : Fin n → α) :
-- imply
  (a * b).map f = a.map f * b.map f := by
-- proof
  ext k
  simp [Function.map]
  apply hf


-- created on 2025-12-03
-- updated on 2026-11-29
