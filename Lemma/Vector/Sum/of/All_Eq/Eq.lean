import Lemma.Vector.Sum.All_Eq
import Lemma.Vector.Sum.eq.Sum_Get
open Fin Vector


/--
attribute generated:
- [path](?lemma=Vector.Sum.of.All_Eq.Eq)
- [fin 2](?lemma=Vector.Sum.of.All_Eq.Eq)
-/
@[path, fin 2]
private lemma main
  [AddCommMonoid α]
  {x : List.Vector α n}
  {y : List.Vector α n'}
-- given
  (h_n : n = n')
  (h : ∀ i : Fin n, x[i] = y[i]'(by grind)) :
-- imply
  x.sum = y.sum := by
-- proof
  subst h_n
  repeat rw [Sum.eq.Sum_Get]
  exact Sum.All_Eq h

@[path, Fun 2]
private lemma Fun
  [AddCommMonoid α]
  {x : Fin n → α}
  {y : Fin n' → α}
-- given
  (h_n : n = n')
  (h : ∀ i : Fin n, x[i] = y[i.cast h_n]) :
-- imply
  x.sum = y.sum := by
-- proof
  subst h_n
  rw [Sum.eq.Sum_Get.fun, Sum.eq.Sum_Get.fun]
  apply Sum.All_Eq
  intro i
  simpa [GetElem.fin, Fin.cast_eq_self] using h i


-- created on 2025-11-06
-- updated on 2026-12-21
