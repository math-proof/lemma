import Lemma.Fin.Sum.of.All_Eq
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
  have h_n := h_n
  repeat rw [Sum.eq.Sum_Get]
  rw [Sum.of.All_Eq h]
  have h_n := h_n
  aesop

@[path, Fun 2]
private lemma Fun
  [AddCommMonoid α]
  {x : Fin n → α}
  {y : Fin n' → α}
-- given
  (h_n : n = n')
  (h : ∀ i : Fin n, x[i] = y[i.cast h_n]) :
-- imply
  x.sumFin = y.sumFin := by
-- proof
  subst h_n
  rw [Sum.eq.Sum_Get.fun, Sum.eq.Sum_Get.fun]
  apply Sum.of.All_Eq
  intro i
  simpa [getElem_fin_fin_apply, Fin.cast_eq_self] using h i


-- created on 2025-11-06
-- updated on 2026-11-30
