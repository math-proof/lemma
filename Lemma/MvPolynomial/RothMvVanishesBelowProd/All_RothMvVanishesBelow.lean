module
public import Lemma.Fin.RothMvVanishesBelow
public import Lemma.Vector.Le0RothMvWeight.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Fin


@[path]
private lemma main
  [CommRing R]
  {m : ℕ}
  {s : Finset J} {P : J → MvPolynomial (Fin m) R}
  {a : J → ℝ} {x : Fin m → R} {r : Fin m → ℕ}
-- given
  (h_P : ∀ j ∈ s, rothMvVanishesBelow (P j) x r (a j)) :
-- imply
  rothMvVanishesBelow (∏ j ∈ s, P j) x r (∑ j ∈ s, a j) := by
-- proof
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro i hi
    simp only [Finset.prod_empty, map_one]
    exact (not_lt_of_ge (Vector.Le0RothMvWeight.RothMvIndex r i) hi).elim
  | @insert j s hjs ih =>
    rw [Finset.prod_insert hjs, Finset.sum_insert hjs]
    exact RothMvVanishesBelow (h_P j (Finset.mem_insert_self _ _))
      (ih fun k hk ↦ h_P k (Finset.mem_insert_of_mem hk))


-- created on 2026-10-21
-- updated on 2026-11-29
