module
public import Lemma.Vector.Le0RothMvWeight.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Fin


@[path]
private lemma main
  [CommRing R]
  {m : ℕ}
  {t : ℝ}
-- given
  (P : MvPolynomial (Fin m) R) (x : Fin m → R) (r : Fin m → ℕ)
  (h_t : t ≤ 0) :
-- imply
  rothMvVanishesBelow P x r t := by
-- proof
  intro i hi
  exact (not_lt_of_ge (Vector.Le0RothMvWeight.RothMvIndex r i) (hi.trans_le h_t)).elim


-- created on 2026-10-21
-- updated on 2026-11-29
