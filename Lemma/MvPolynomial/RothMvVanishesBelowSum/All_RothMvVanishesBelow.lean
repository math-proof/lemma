module
public import Lemma.Fin.RothMvVanishesBelow0
public import Lemma.Fin.RothMvVanishesBelowAdd
open MathlibExt.NumberTheory.RothAuxiliary Fin


@[path]
private lemma main
  [CommRing R]
  {m : ℕ}
  {s : Finset J} {P : J → MvPolynomial (Fin m) R}
  {x : Fin m → R} {r : Fin m → ℕ} {t : ℝ}
-- given
  (h_P : ∀ j ∈ s, rothMvVanishesBelow (P j) x r t) :
-- imply
  rothMvVanishesBelow (∑ j ∈ s, P j) x r t := by
-- proof
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using RothMvVanishesBelow0 x r t
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs]
    exact RothMvVanishesBelowAdd (h_P j (Finset.mem_insert_self _ _))
      (ih fun k hk ↦ h_P k (Finset.mem_insert_of_mem hk))


-- created on 2026-10-21
-- updated on 2026-11-29
