import Lemma.Vector.GetExp.eq.ExpGet
open Exp Vector


/--
attribute generated:
- [path](?lemma=Vector.MapExp.eq.ExpMap.of.All_EqUFnExp_ExpUFn)
- [comm](?lemma=Vector.MapExp.eq.ExpMap.of.All_EqUFnExp_ExpUFn)
-/
@[path, comm]
private lemma main
  [Exp α]
  [Exp β]
  {f : α → β}
-- given
  (hf : ∀ x, f (exp x) = exp (f x))
  (v : List.Vector α n) :
-- imply
  (exp v).map f = exp (v.map f) := by
-- proof
  ext i
  simp [List.Vector.get_map, GetExp.eq.ExpGet.fin]
  apply hf

@[path, comm]
private lemma Fun
  [Exp α]
  [Exp β]
  {f : α → β}
-- given
  (hf : ∀ x, f (exp x) = exp (f x))
  (v : Fin n → α) :
-- imply
  (exp v).map f = exp (v.map f) := by
-- proof
  funext i
  exact hf v[i]


-- created on 2026-07-28
-- updated on 2026-11-29
